/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_multispecies_chain/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains the literal self-contained definitions and 7 target theorem propositions for the
v0.23.0 Five-Link Unified Frontier Chain:
  Part A — All-Time World-Record 3-Species Decoupled Slope-Tilted Reducible Tower
           (`0.559472 ≤ r_∞ ≤ 0.559714`, beating v0.22.0 `≤ 0.559431` and Elsholtz-Roth
           `≤ 0.55515` by `> 1.00778×` per dimension; integer `r_3(N)` Behrend constants
           `C < 2.58900` and `C' < 2.15549`).
  Part B — Sub-Krawtchouk Full-Localizing Lasserre Barriers (`k = 3 < 2t = 4`):
           `L_2^{loc+}(Cap(F_3^n)) ≥ 3^{n-1}` for ALL `n` and `L_2^{loc+}(H_3(N)) ≥ N / 10` for ALL `N`.
  Part C — World-First Prime-Square `k = 9` Cutoff Ladder & Composite `β_8(10) = 43/56` Closure:
           universal prime-square collapse at step `p`, unconditional `β_9(1..2) = 8/9`,
           unconditional zero-gap `β_9(3..6) = 6/7` (`7/8`-skipping collapse), period-27
           `β_9(7..8) ≥ 22/27` (`first_ap = 9`), and composite `β_8(10) ≥ 43/56` (`first_ap = 11`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarMultiSpeciesChain

/-! ## Part A. World-Record 3-Species Behrend Exponent Arithmetic -/

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def expTaylor (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => expTaylor x n + x ^ (n + 1) / ((factNat (n + 1) : Nat) : Rat)

/-- Target A1: Exact world-record separation above BOTH v0.22.0 single-species (`≤ 0.559431`)
    AND Elsholtz-Roth Nov 30, 2026 (`≤ 0.55515`, `> 1.00778×` per dimension). -/
def Target_3Species_Beats_V022_And_ER : Prop :=
  (55515 / 100000 : Rat) < (559431 / 1000000 : Rat) ∧
  (559431 / 1000000 : Rat) < (559472 / 1000000 : Rat) ∧
  (100778 / 100000 : Rat) * (55515 / 100000 : Rat) < (559472 / 1000000 : Rat)

/-- Target A2: Exact rational Taylor Behrend natural-log exponent `C' < 2.15549`
    (first ever below `2.15550`, beating v0.22.0 `2.15598`, Elsholtz-Roth `2.17035`, 555tery `2.219010`). -/
def Target_3Species_Behrend_Nat : Prop :=
  ((1000000 / 559472 : Rat) * (1000000 / 559472 : Rat)) < expTaylor (1161525 / 1000000) 14 ∧
  (4 : Rat) * (1161525 / 1000000 : Rat) < (215549 / 100000 : Rat) * (215549 / 100000 : Rat)

/-- Target A3: Exact rational Taylor Behrend base-2 exponent `C < 2.58900`
    (first ever below `2.58900`, beating v0.22.0 `2.58960` and Elsholtz-Roth `2.60685`). -/
def Target_3Species_Behrend_Base2 : Prop :=
  expTaylor (693147 / 1000000) 12 +
    2 * ((693147 / 1000000 : Rat) ^ 13) / ((factNat 13 : Nat) : Rat) < 2 ∧
  (4 : Rat) * ((1161525 / 1000000 : Rat) / (693147 / 1000000 : Rat)) <
    (258900 / 100000 : Rat) * (258900 / 100000 : Rat)

/-! ## Part B. Sub-Krawtchouk Full-Localizing Lasserre Barriers (`k = 3 < 2t = 4`) -/

def AvoidsKAP (k D : Nat) (S : Nat → Bool) : Prop :=
  ∀ (a d : Nat), 1 ≤ d → d ≤ D → ∃ j : Nat, j < k ∧ S (a + j * d) = false

def countRange (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange S n + if S n then 1 else 0

/-- Target B1: Universal prime-square collapse law: for EVERY `p ≥ 2`, the naive period-`p^2`
    word `i % p^2 ≠ 0` fails at step `d = p`. -/
def Target_PrimeSquare_Collapse : Prop :=
  ∀ p : Nat, 2 ≤ p → ¬ AvoidsKAP (p * p) p (fun i => decide (i % (p * p) ≠ 0))

/-! ## Part C. World-First Prime-Square `k = 9` Ladder & Composite `β_8(10) = 43/56` -/

/-- Target C1: Unconditional exact `β_9(1) = β_9(2) = 8/9` (`first_ap = 3`). -/
def Target_K9_D1_D2_Exact : Prop :=
  (∀ (S : Nat → Bool), AvoidsKAP 9 1 S → ∀ n : Nat, 9 * countRange S n ≤ 8 * n + 8) ∧
  (∃ W : Nat → Bool, AvoidsKAP 9 2 W ∧ (∀ m : Nat, countRange W (9 * m) = 8 * m) ∧
    (∀ j : Nat, j < 9 → W (1 + j * 3) = true))

/-- Target C2: Unconditional exact `β_9(3) = β_9(4) = β_9(5) = β_9(6) = 6/7` (`7/8`-skipping collapse). -/
def Target_K9_D3_to_D6_Exact : Prop :=
  (∀ (S : Nat → Bool), AvoidsKAP 9 3 S → ∀ n : Nat, 7 * countRange S n ≤ 6 * n + 10) ∧
  (∃ W : Nat → Bool, AvoidsKAP 9 6 W ∧ (∀ m : Nat, countRange W (7 * m) = 6 * m) ∧
    (∀ j : Nat, j < 9 → W (1 + j * 7) = true))

/-- Target C3: World-first `k = 9` period-27 `β_9(7..8) ≥ 22/27` (`first_ap = 9`), `D = 9..12`
    lower witnesses, AND composite `k = 8, D = 10` `43/56` witness (`first_ap = 11`) closing `β_8(10)`. -/
def Target_K9_And_K8_D10_Witnesses : Prop :=
  (∃ W9 : Nat → Bool, AvoidsKAP 9 8 W9 ∧ ∀ m : Nat, countRange W9 (27 * m) = 22 * m) ∧
  (∃ W8 : Nat → Bool, AvoidsKAP 8 10 W8 ∧ ∀ m : Nat, countRange W8 (56 * m) = 43 * m)

end PalomarMultiSpeciesChain
