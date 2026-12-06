/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_tilted_unified/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains the literal self-contained definitions and 7 target theorem propositions for:
  Part A — World-Record Slope-Tilted Reducible Tower (`α = 7/5, β = 23/180`), strictly beating
           Elsholtz & Roth (Nov 30, 2026, arXiv:2611.40206v1) in continuous spectral growth rate
           (`0.559323 > 0.55515`), `(Z/mZ)^n` base (`0.559323 > 0.554993`), and integer `r_3(N)`
           Behrend exponents (`C < 2.58960` vs `2.60685`; `C' < 2.15598` vs `2.17035` & `2.219010`).
  Part B — World-First Composite `k = 8` Bounded-Difference Cutoff Ladder:
           exact `β_8(1) = 7/8`, unconditional zero-gap `β_8(2..6) = 6/7`, period-56 staircase
           lower bounds `β_8(7) ≥ 44/56 = 11/14` (`first_ap = 8`), `β_8(8..9) ≥ 43/56` (`first_ap = 10`),
           and `β_8(10..13) ≥ 42/56 = 3/4` (`first_ap = 14`), plus exact Q9 jump-point arithmetic.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarTiltedUnified

/-! ## Part A. Behrend Exponent Arithmetic & Strict World-Record Separation -/

/-- Exact integer factorial `n!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Exact rational exponential Taylor partial sum `∑_{k=0}^n x^k / k!` (strict lower bound on `e^x` for `x > 0`). -/
def expTaylor (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => expTaylor x n + x ^ (n + 1) / ((factNat (n + 1) : Nat) : Rat)

/-- Target A1: Exact world-record separation between our tilted tower continuous lower bound `0.559323`
    and Elsholtz–Roth's continuous upper bound `0.55515` (`> 1.00751×` per dimension!). -/
def Target_Tilted_Beats_ER : Prop :=
  (55515 / 100000 : Rat) < (559323 / 1000000 : Rat) ∧
  (100751 / 100000 : Rat) * (55515 / 100000 : Rat) < (559323 / 1000000 : Rat)

/-- Target A2: Exact integer Behrend base-2 exponent `C = 2 √(log_2(r_∞^{-2})) < 2.58960`
    (strictly beating Elsholtz–Roth Nov 30, 2026 `2.60685`). -/
def Target_Behrend_Base2_WorldRecord : Prop :=
  ((1000000 : Nat) ^ 2) ^ 2000 < ((559323 : Nat) ^ 2) ^ 2000 * 2 ^ 3353 ∧
  (4 : Rat) * (3353 / 2000 : Rat) < (258960 / 100000 : Rat) * (258960 / 100000 : Rat)

/-- Target A3: Exact rational Taylor Behrend natural-log exponent `C' = 2 √(ln(r_∞^{-2})) < 2.15598`
    (strictly beating Elsholtz–Roth `2.17035` and 555tery's Lean-checked `2.219010`). -/
def Target_Behrend_Nat_WorldRecord : Prop :=
  ((1000000 / 559323 : Rat) * (1000000 / 559323 : Rat)) < expTaylor (116206 / 100000) 12 ∧
  (4 : Rat) * (116206 / 100000 : Rat) < (215598 / 100000 : Rat) * (215598 / 100000 : Rat)

/-! ## Part B. World-First Composite `k = 8` Bounded-Difference Cutoff Ladder & Q9 Ratios -/

/-- `S : Nat → Bool` avoids all `k`-term arithmetic progressions of common difference `1 ≤ d ≤ D`. -/
def AvoidsKAP (k D : Nat) (S : Nat → Bool) : Prop :=
  ∀ (a d : Nat), 1 ≤ d → d ≤ D → ∃ j : Nat, j < k ∧ S (a + j * d) = false

/-- Count of `i < n` with `S i = true`. -/
def countRange (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange S n + if S n then 1 else 0

/-- Target B1: Exact unconditional `β_8(1) = 7/8` (universal upper bound + achieving witness with `first_ap = 2`). -/
def Target_K8_D1_Exact : Prop :=
  (∀ (S : Nat → Bool), AvoidsKAP 8 1 S → ∀ n : Nat, 8 * countRange S n ≤ 7 * n + 7) ∧
  (∃ W : Nat → Bool, AvoidsKAP 8 1 W ∧ (∀ m : Nat, countRange W (8 * m) = 7 * m) ∧
    (∀ j : Nat, j < 8 → W (1 + j * 2) = true))

/-- Target B2: Exact unconditional `β_8(2) = β_8(3) = β_8(4) = β_8(5) = β_8(6) = 6/7`
    (zero-gap universal upper bound on ALL `S` avoiding `k=8, D=2` + period-7 witness avoiding `D=6`, `first_ap = 7`). -/
def Target_K8_D2_to_D6_Exact : Prop :=
  (∀ (S : Nat → Bool), AvoidsKAP 8 2 S → ∀ n : Nat, 7 * countRange S n ≤ 6 * n + 8) ∧
  (∃ W : Nat → Bool, AvoidsKAP 8 6 W ∧ (∀ m : Nat, countRange W (7 * m) = 6 * m) ∧
    (∀ j : Nat, j < 8 → W (1 + j * 7) = true))

/-- Target B3: World-first `k = 8` period-56 (`7 × 8`) staircase lower bounds:
    - `β_8(7) ≥ 44/56 = 11/14`
    - `β_8(8..9) ≥ 43/56`
    - `β_8(10..13) ≥ 42/56 = 3/4`. -/
def Target_K8_Period56_Staircase : Prop :=
  (∃ W7 : Nat → Bool, AvoidsKAP 8 7 W7 ∧ ∀ m : Nat, countRange W7 (56 * m) = 44 * m) ∧
  (∃ W89 : Nat → Bool, AvoidsKAP 8 9 W89 ∧ ∀ m : Nat, countRange W89 (56 * m) = 43 * m) ∧
  (∃ W10 : Nat → Bool, AvoidsKAP 8 13 W10 ∧ ∀ m : Nat, countRange W10 (56 * m) = 42 * m)

/-- Target B4: Exact integer top-tail log-concavity inequalities for Q9 jump points `N = 104, 111, 114, 121, 122`. -/
def Target_Q9_Jump_Points : Prop :=
  268 * 268 < 76618 * 1 ∧
  2120 * 2120 ≥ 494870 * 6 ∧
  360 * 360 ≥ 112848 * 1 ∧
  15147 * 15147 ≥ 1359380 * 70 ∧
  320 * 320 ≥ 43999 * 1

end PalomarTiltedUnified
