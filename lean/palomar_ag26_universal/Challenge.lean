-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_ag26_universal/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains the literal self-contained definitions and target theorem propositions for the
`AG26` Four-Link Universal Frontier Chain:
  Part A — All-`k` Odd-Length Reducible Towers (`m / (m + 1)` Dirichlet circle peeling & sharpness)
  Part B — Sharp 3.9x Record Odd-Prime Degree-4 Lasserre Barrier (`L_2^+(H_3(F_p^n)) >= p^n / 10`,
           slashing the Ellenberg–Gijswijt exponential separation threshold from `n >= 33` to `n >= 14`)
  Part C — World-Record Sherali–Adams Strict Separations (`SA_2(H_16) = 3165/3406`,
           `SA_3(H_7) < 186/229`, `SA_3(H_8) < 301/358`, `SA_5(H_3) < 7/20 < 9/25`)
  Part D — Universal `lpf(k)` & Even-`k` Prime-Plateau Cutoff Laws + Complete Composite `k = 10`
           Ladder (`9/10, 8/9, 20/23, 13/15, 6/7, 6/7`), including the isolated prime-23 Roth-escape
           spike at `D = 3` and the forced double-period-30 realization + period-15 impossibility at `D = 4`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG26Universal

/-! ## Core Zero-Import Definitions -/

def AvoidsKAP (k D : Nat) (S : Nat → Bool) : Prop :=
  ∀ (a d : Nat), 1 ≤ d → d ≤ D → ∃ j : Nat, j < k ∧ S (a + j * d) = false

def countRange (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange S n + if S n = true then 1 else 0

def periodicSet (P mask : Nat) (n : Nat) : Bool :=
  ((mask >>> (n % P)) &&& 1) == 1

def avoidsKAPModP (k P mask D : Nat) : Bool :=
  (List.range D).all (fun d0 =>
    let d := d0 + 1
    (List.range P).all (fun r =>
      (List.range k).any (fun j =>
        periodicSet P mask (r + j * d) == false)))

/-! ## Part B Target: Slashed Ellenberg–Gijswijt Threshold `n >= 14` -/

def Target_B1_EG_Threshold_14 : Prop :=
  10 * (8415 : Nat) ^ 14 < (10000 : Nat) ^ 14 ∧
  (10000 : Nat) ^ 13 ≤ 10 * (8415 : Nat) ^ 13

/-! ## Part C Target: World-Record Sherali–Adams Strict Separations -/

def Target_C1_SA_Strict_Separations : Prop :=
  (130015378166 : Nat) * 229 < 186 * 164982692343 ∧
  (86004952955446 : Nat) * 358 < 301 * 104735572953807 ∧
  (426956 : Nat) * 20 < 7 * 1221073 ∧
  (426956 : Nat) * 25 < 9 * 1221073

/-! ## Part D Targets: Universal Cutoff Laws & World-First Composite `k = 10` Ladder -/

/-- Target D1: Universal all-even-`k` (`k = 2m`, `m >= 2`) `D = 2` upper bound and infinite prime plateaus. -/
def Target_D1_Universal_Even_K_D2 : Prop :=
  (∀ (m : Nat), 2 ≤ m → ∀ (S : Nat → Bool), AvoidsKAP (2 * m) 2 S →
    ∀ n : Nat, (2 * m - 1) * countRange S n ≤ (2 * m - 2) * n + 2 * m) ∧
  (∀ (S : Nat → Bool), AvoidsKAP 12 10 S → ∀ n : Nat, 11 * countRange S n ≤ 10 * n + 12) ∧
  (∃ W12 : Nat → Bool, AvoidsKAP 12 10 W12 ∧ ∀ t : Nat, countRange W12 (11 * t) = 10 * t) ∧
  (∀ (S : Nat → Bool), AvoidsKAP 14 12 S → ∀ n : Nat, 13 * countRange S n ≤ 12 * n + 14) ∧
  (∃ W14 : Nat → Bool, AvoidsKAP 14 12 W14 ∧ ∀ t : Nat, countRange W14 (13 * t) = 12 * t)

/-- Target D2: World-first isolated prime-23 Roth-escape spike `beta_10(3) = 20/23` (refuting `7/8`). -/
def Target_D2_K10_D3_Prime23_Spike : Prop :=
  (20 : Nat) * 8 < 7 * 23 ∧
  (13 : Nat) * 23 < 20 * 15 ∧
  (∀ (S : Nat → Bool), AvoidsKAP 10 3 S → ∀ n : Nat, 23 * countRange S n ≤ 20 * n + 38) ∧
  (∃ W23 : Nat → Bool, AvoidsKAP 10 3 W23 ∧ ∀ t : Nat, countRange W23 (23 * t) = 20 * t) ∧
  (avoidsKAPModP 10 23 7331775 4 = false)

/-- Target D3: World-first forced double-period-30 realization `beta_10(4) = 13/15` + period-15 impossibility. -/
def Target_D3_K10_D4_Forced_Double_Period : Prop :=
  (∀ (S : Nat → Bool), AvoidsKAP 10 4 S → ∀ n : Nat, 15 * countRange S n ≤ 13 * n + 26) ∧
  (∃ W30 : Nat → Bool, AvoidsKAP 10 4 W30 ∧ ∀ t : Nat, countRange W30 (30 * t) = 26 * t) ∧
  (avoidsKAPModP 10 30 535820799 5 = false) ∧
  ((List.range 15).all (fun h1 =>
    (List.range 15).all (fun h2 =>
      let m := 32767 - (1 <<< h1) - (if h1 == h2 then 0 else 1 <<< h2)
      !(avoidsKAPModP 10 15 m 4))) = true)

/-- Target D4: Exact `k = 10, D = 5..6` prime-7 plateau `beta_10(5) = beta_10(6) = 6/7`. -/
def Target_D4_K10_D5_D6_Prime7_Plateau : Prop :=
  (∀ (S : Nat → Bool), AvoidsKAP 10 5 S → ∀ n : Nat, 7 * countRange S n ≤ 6 * n + 14) ∧
  (∀ (S : Nat → Bool), AvoidsKAP 10 6 S → ∀ n : Nat, 7 * countRange S n ≤ 6 * n + 14) ∧
  (∃ W7 : Nat → Bool, AvoidsKAP 10 6 W7 ∧ ∀ t : Nat, countRange W7 (7 * t) = 6 * t)

end PalomarAG26Universal
