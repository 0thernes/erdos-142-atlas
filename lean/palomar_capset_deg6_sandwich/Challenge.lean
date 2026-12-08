-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_capset_deg6_sandwich/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains literal self-contained definitions and 4 target theorem propositions for the
Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Frontier Chain:
  1. `Target_CapSet_Deg6_Exp_Gap_And_Sandwich`:
     Arithmetic crossover `6·2756^n<3000^n` (`n≥22`) and numeric sandwich constants.
     (Pure arithmetic; the Degree-6 relaxation itself is not formalized in this target.
     The Lean identifier is kept unchanged because it is pinned in `formalization.yaml`.)
     Includes exact Link 2
     Shear-Fourier basis check `1 + 2(q-1) + (q-1)(q-2) = q^2`, exact shifted-polynomial
     nonpositivity lemma (`∀ q >= 9`), exact `2.67x` sandwich compression & `13/300` separation
     below Order-2 localizing Lasserre (`1/6 < 47/200 < 29/100 < 1/3`).
  2. `Target_F33_Cap9_Cap20_And_Floor_Separation`:
     Explicit affine-line-free 9-cap in `F_3^3` and 20-cap in `F_3^4`, exact integer
     floor-straddling chain `9 < 91/10 < 10 < 52/5`, and exact positive-definite Sylvester
     principal minors of the `F_3^3` Order-2 Fourier Parseval blocks `Q0` and `Qa`.
  3. `Target_Universal_Coprime_SA2_NoGo_All_K`:
     Universal infinite-window coprime-step Sherali–Adams Round-2 no-go theorem for every
     integer `k >= 5`: `yModK3 k` achieves density `C(k) = (k^2 - 4k + 5)/(k^2 - 3k + 4) > R(k, 2)`,
     passes all `SA_2` boolean atoms (`|I| + |J| <= 3`), satisfies every lifted `k`-AP constraint
     for every coprime step `Nat.gcd d k = 1` across all of `Nat` with no window bound, and
     breaks sharply on every non-coprime step `Nat.gcd d k > 1` with exact slack `-(k - 2) < 0`.
  4. `Target_Odd_Unit_Det_And_H17_Law`:
     Exact closed-form Round-2 Rook-Placement polynomials (`∀ k >= 3`), universal determinant-2
     convergent identity, exact unit-determinant `+1` halving law for every odd `k = 2m + 1`,
     and exact prime rung `k = 17` (`R(17, 2) = 3856/4129`, convergent `113/121`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetDeg6Sandwich

/-! ## Part 1. F_3^n Affine Lines, Degree-6 Cap-Set Sandwich & Shifted Polynomials -/

def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 3 + y % 3) % 3) + 3 * f3Add n (x / 3) (y / 3)

def f3Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => ((3 - x % 3) % 3) + 3 * f3Neg n (x / 3)

def f3Third (n x y : Nat) : Nat := f3Neg n (f3Add n x y)

def HasAffineLine (n : Nat) (S : List Nat) : Bool :=
  S.any (fun a => S.any (fun b => a != b && S.contains (f3Third n a b)))

def shiftedPoly (d0 d1 d2 d3 d4 q : Int) : Int :=
  let u := q - 9
  d0 + d1 * u + d2 * u * u + d3 * u * u * u + d4 * u * u * u * u

def Target_CapSet_Deg6_Exp_Gap_And_Sandwich : Prop :=
  (∀ n : Nat, 22 ≤ n → 6 * (2756 : Nat) ^ n < (3000 : Nat) ^ n) ∧
  (∀ q : Int, 1 + 2 * (q - 1) + (q - 1) * (q - 1) = q * q) ∧
  (∀ d0 d1 d2 d3 d4 q : Int, 9 ≤ q → d0 ≤ 0 → d1 ≤ 0 → d2 ≤ 0 → d3 ≤ 0 → d4 ≤ 0 →
    shiftedPoly d0 d1 d2 d3 d4 q ≤ 0) ∧
  (∀ q : Int, 9 ≤ q → (47 * q + 99) ≤ 58 * q) ∧
  (1 * 200 < 47 * 6 ∧ 47 * 100 < 29 * 200 ∧
   300 * 29 + 13 * 100 = 100 * 100 ∧
   266 * 280 * (47 * 3 - 100) < 100 * 600 * (13 * 7 - 40))

/-! ## Part 2. F_3^3 Cap-Set Exact Floor-Straddling Witnesses -/

def cap9_F33 : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26]
def cap20_F34 : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26, 27, 40, 41, 43, 44, 46, 47, 48, 51, 63, 72]

def sylvester3Pos (a00 a01 a02 a11 a12 a22 : Int) : Prop :=
  0 < a00 ∧
  0 < a00 * a11 - a01 * a01 ∧
  0 < a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) + a02 * (a01 * a12 - a11 * a02)

def Target_F33_Cap9_Cap20_And_Floor_Separation : Prop :=
  (cap9_F33.length = 9 ∧ cap9_F33.Nodup ∧ (∀ x ∈ cap9_F33, x < 27) ∧ HasAffineLine 3 cap9_F33 = false) ∧
  (cap20_F34.length = 20 ∧ cap20_F34.Nodup ∧ (∀ x ∈ cap20_F34, x < 81) ∧ HasAffineLine 4 cap20_F34 = false) ∧
  (9 * 10 < 91 ∧ 91 < 10 * 10 ∧ 10 * 5 < 52) ∧
  sylvester3Pos 47385000 18252000 6602661 7034118 2545790 921775 ∧
  sylvester3Pos 2389608 1284912 (-1354392) 691326 (-728280) 768792

/-! ## Part 3 & Part 4. Universal Coprime-Step SA_2 No-Go & Odd Unit-Determinant Law -/

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

def rookBoard : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | m + 1, n + 1 => rookBoard (m + 1) n + (m + 1) * rookBoard m n

def rookNum (k r : Nat) : Nat := (k - 1) * rookBoard (k - 2) r
def rookD (k r : Nat) : Nat := rookBoard (k - 1) (r + 1)

def rookNum2 (k : Int) : Int := k * k * k - 4 * k * k + 6 * k - 3
def rookDen2 (k : Int) : Int := k * k * k - 3 * k * k + 5 * k - 2
def convNum2 (k : Int) : Int := k * k - 4 * k + 5
def convDen2 (k : Int) : Int := k * k - 3 * k + 4

def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

def saAtomMulX (y : List Nat → Int) (I J : List Nat) (x : Nat) : Int :=
  if x ∈ I then saAtom y I J
  else if x ∈ J then 0
  else saAtom y (x :: I) J

def y0Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 3 * (k : Int) + 4)
def y1Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 4 * (k : Int) + 5)
def y2Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 5 * (k : Int) + 7)
def yGenMod (k : Nat) : Int := ((k : Int) - 3) * ((k : Int) * (k : Int) - 5 * (k : Int) + 7)
def y2RepMod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 6 * (k : Int) + 10)
def yAll3Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 6 * (k : Int) + 9)

def yTripleMod (k a b c : Nat) : Int :=
  let ra := a % k; let rb := b % k; let rc := c % k
  if ra = rb ∧ rb = rc then yAll3Mod k
  else if ra ≠ rb ∧ ra ≠ rc ∧ rb ≠ rc then yGenMod k
  else y2RepMod k

def yModK3 (k : Nat) : List Nat → Int
  | [] => y0Mod k
  | [_] => y1Mod k
  | [_, _] => y2Mod k
  | [a, b, c] => yTripleMod k a b c
  | _ => 0

def Target_Universal_Coprime_SA2_NoGo_All_K : Prop :=
  (∀ k : Nat, 5 ≤ k →
    0 < yModK3 k [] ∧
    convDen2 (k : Int) * yModK3 k [0] = convNum2 (k : Int) * yModK3 k [] ∧
    (rookNum k 2 : Int) * yModK3 k [] < (rookD k 2 : Int) * yModK3 k [0]) ∧
  (∀ (k : Nat) (I J : List Nat), 5 ≤ k → I.length + J.length ≤ 3 → 0 ≤ saAtom (yModK3 k) I J) ∧
  (∀ (k a d : Nat) (I J : List Nat), 5 ≤ k → 1 ≤ d → Nat.gcd d k = 1 →
    I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) → I.length + J.length ≤ 2 →
    0 ≤ ((k - 1 : Nat) : Int) * saAtom (yModK3 k) I J -
      sumR k (fun j => saAtomMulX (yModK3 k) I J (a + j * d))) ∧
  (∀ (k d : Nat), 5 ≤ k → 1 ≤ d → 1 < Nat.gcd d k →
    ((k - 1 : Nat) : Int) * saAtom (yModK3 k) [] [1, 1 + k] -
      sumR k (fun j => saAtomMulX (yModK3 k) [] [1, 1 + k] (0 + j * d)) = -((k : Int) - 2))

def Target_Odd_Unit_Det_And_H17_Law : Prop :=
  (∀ k : Nat, 3 ≤ k → (rookNum k 2 : Int) = rookNum2 (k : Int) ∧ (rookD k 2 : Int) = rookDen2 (k : Int)) ∧
  (∀ k : Int, convNum2 k * rookDen2 k - convDen2 k * rookNum2 k = 2) ∧
  (∀ m : Int,
    let k := 2 * m + 1
    let pm := 2 * m * m - 2 * m + 1
    let qm := 2 * m * m - m + 1
    2 * pm = convNum2 k ∧ 2 * qm = convDen2 k ∧ pm * rookDen2 k - qm * rookNum2 k = 1) ∧
  (rookNum 17 2 = 3856 ∧ rookD 17 2 = 4129 ∧ 113 * 4129 - 121 * 3856 = 1)

end PalomarCapSetDeg6Sandwich
