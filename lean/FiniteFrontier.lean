/-
Erdős #142 — finite-frontier Lean checks.

These are the finite, decidable statements behind the strict-prefix witnesses and
the small opposite-regime table.  They are kernel-checked by `decide`; no Mathlib,
no `native_decide`, no axioms.  They do **not** prove the asymptotic formula.

Scope:
  * the period-28 word is 3-AP-free for steps 1..27 and fails at 28;
  * the period-52 word is 3-AP-free for steps 1..51 and fails at 52;
  * the two words have 8 and 12 ones, i.e. densities 2/7 and 3/13;
  * selected exact opposite-regime values for 1 ≤ N ≤ 2k.
-/

namespace Erdos142Finite

set_option maxRecDepth 100000

/-- `w` is free of cyclic 3-term progressions of every step `1..D`,
    with the residues read modulo `w.length`. -/
def cyclicFreeUpTo (D : Nat) (w : List Bool) : Bool :=
  (List.range w.length).all fun a =>
    (List.range (D + 1)).all fun d =>
      d == 0 || !(w[a]! && w[(a + d) % w.length]! && w[(a + 2 * d) % w.length]!)

/-- The 28-residue word `{0,1,3,4,9,10,12,13}`. -/
def period28 : List Bool :=
  [true, true, false, true, true, false, false, false, false, true, true, false,
   true, true, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false]

/-- The 52-residue word `{0,1,3,7,8,10,18,32,37,38,41,43}`. -/
def period52 : List Bool :=
  [true, true, false, true, false, false, false, true, true, false, true, false,
   false, false, false, false, false, false, true, false, false, false, false, false,
   false, false, false, false, false, false, false, false, true, false, false, false,
   false, true, true, false, false, true, false, true, false, false, false, false,
   false, false, false, false]

theorem period28_free_27 : cyclicFreeUpTo 27 period28 = true := by decide
theorem period28_fails_28 : cyclicFreeUpTo 28 period28 = false := by decide
theorem period28_ones : period28.count true = 8 := by decide
theorem period28_density : 8 * 7 = 2 * 28 := by decide

theorem period52_free_51 : cyclicFreeUpTo 51 period52 = true := by decide
theorem period52_fails_52 : cyclicFreeUpTo 52 period52 = false := by decide
theorem period52_ones : period52.count true = 12 := by decide
theorem period52_density : 12 * 13 = 3 * 52 := by decide

/-! ### Small opposite-regime values -/

def bit (mask i : Nat) : Bool := mask.testBit i

/-- `mask` is a `k`-AP-free subset of `[0, N)`. -/
def apFreeMask (k N mask : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      d == 0 || decide (N ≤ a + (k - 1) * d) ||
        !((List.range k).all fun i => bit mask (a + i * d))

def maskSize (N mask : Nat) : Nat :=
  (List.range N).foldl (fun c i => if bit mask i then c + 1 else c) 0

/-- `r k N`, by exhaustive bitmask search (small `N` only). -/
def r (k N : Nat) : Nat :=
  ((List.range (2 ^ N)).filter (apFreeMask k N)).foldl
    (fun best mask => max best (maskSize N mask)) 0

-- N = 2k - 1, k = 4 even: N - 2 = 5
theorem r_4_7 : r 4 7 = 5 := by decide
-- N = 2k, k = 4: N - 2 = 6
theorem r_4_8 : r 4 8 = 6 := by decide
-- k <= N <= 2k - 2: N - 1 = 5
theorem r_4_6 : r 4 6 = 5 := by decide
-- N = 2k - 1, k = 5 odd: N - 1 = 8
theorem r_5_9 : r 5 9 = 8 := by decide

end Erdos142Finite
