import LasserreAllLevelBarrier
import Lasserre2Sharp10
import RookFolnerTower
import Z4SurplusCollapse
import SabatiniNilpotentBridge
import CyclicSaturationSqrt

-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Challenge Specification — Interlocked Frontier Chain (`palomar_frontier_chain`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Palomar challenge specification
packaging all 4 interlocked frontier links (6 Lean 4.35.0 modules, 40 headline theorems).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarFrontierChain

open LasserreAllLevelBarrier (FeasibleLt localizingQuad4 muAllLevel)
open Lasserre2Cert (Supp4 FeasibleL2)
open RookFolnerSA (SARoundSymFeasible rookY)
open SAHierarchyExact (sumR)
open Z4RankObstruction (Z4Pow)
open Order64Abelian (FinGroup subsetCard)
open Order64Twist2Def (Twist2)
open SabatiniNilpotentBridge (IsClass2 IsAbelian IsCentral APkFree UpperBoundK ExactMaxK
  Heis3 F3Cube Twist2CenterH0 twist2H0Embed)
open CyclicSaturationSqrt (IsComplete3APFreeMod)
open PrimeBaseSaturation (IsMaximalAPFree energyPQ)

/-- Challenge 1A: All-level non-negative Lasserre linear barrier `L_t^+(H_k(N)) ≥ N/5`
    for every `t ≥ 2`, `k ≥ 2t`, and `N : Nat`. -/
def Challenge_LasserreAllLevel : Prop :=
  ∀ {k t : Nat}, 2 ≤ t → 2 * t ≤ k → ∀ N : Nat,
    ∃ μ : List Nat → Int,
      FeasibleLt k t N (5 ^ (2 * t)) μ ∧
      (∀ S, 0 ≤ μ S) ∧
      5 * LasserreAllLevelBarrier.sumObj N μ = (N : Int) * ((5 ^ (2 * t) : Nat) : Int)

/-- Challenge 1B: Inequality-localized Order-2 Lasserre moment matrix PSD on `H_4(N)`
    for every 4-AP `(p, p+d, p+2d, p+3d) ⊂ [0, N)`. -/
def Challenge_Lasserre2H4Localized : Prop :=
  ∀ (N p d : Nat), 0 < d → p + 3 * d < N → ∀ (v : List Nat → Int),
    0 ≤ localizingQuad4 N p (p + d) (p + 2 * d) (p + 3 * d) (muAllLevel 2 7 4 2) v

/-- Challenge 1C: Sharp Order-2 Lasserre linear barrier `L_2^+(H_3(N)) ≥ N/10` for every `N : Nat`. -/
def Challenge_Lasserre2Sharp10 : Prop :=
  ∀ N : Nat,
    ∃ μ : Supp4 → Int,
      FeasibleL2 N 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * Lasserre2Cert.sumObj N μ = (N : Int) * 60000

/-- Challenge 2A: Exact zero-gap asymptotic limit `lim_{N → ∞} SA_2(H_6(N))/N = 105/136`. -/
def Challenge_SA2H6Exact : Prop :=
  (∀ N : Nat, SARoundSymFeasible 6 2 N 136 (rookY 6 2) ∧
    sumR N (fun i => rookY 6 2 [i]) = (N : Int) * 105) ∧
  (∀ m : Nat, 1 ≤ m →
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∀ (D : Nat) (y : List Nat → Int),
        SARoundSymFeasible 6 2 N D y →
          (136 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
            ((105 : Int) * (m : Int) + 136) * (N : Int) * (D : Int))

/-- Challenge 2B: Unconditional 5-tier strict asymptotic Sherali–Adams separation tower on `H_3(N)`. -/
def Challenge_SAFiveTierTower : Prop :=
  (∀ N : Nat, SARoundSymFeasible 3 4 N 31 (rookY 3 4) ∧
    sumR N (fun i => rookY 3 4 [i]) = (N : Int) * 10) ∧
  (∀ m : Nat, 1 ≤ m →
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∀ (D : Nat) (y : List Nat → Int),
        SARoundSymFeasible 3 4 N D y →
          (8 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
            ((3 : Int) * (m : Int) + 8) * (N : Int) * (D : Int)) ∧
  (∀ N : Nat, SARoundSymFeasible 3 3 N 21 (rookY 3 3) ∧
    sumR N (fun i => rookY 3 3 [i]) = (N : Int) * 8) ∧
  (∀ m : Nat, 1 ≤ m →
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∀ (D : Nat) (y : List Nat → Int),
        SARoundSymFeasible 3 3 N D y →
          (61 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
            ((24 : Int) * (m : Int) + 61) * (N : Int) * (D : Int)) ∧
  ((10 : Int) * 8 ≤ 3 * 31 ∧
   (3 : Int) * 21 < 8 * 8 ∧
   (8 : Int) * 61 ≤ 24 * 21 ∧
   (24 : Int) * 13 < 6 * 61 ∧
   (6 : Int) * 7 < 4 * 13 ∧
   (4 : Int) * 3 < 2 * 7)

/-- Challenge 3A: Exponential `(ℤ/4ℤ)^n` surplus collapse `α_4((ℤ/4ℤ)^n) ≤ 2^(2n-1) + n + 1` all `n ≥ 2`. -/
def Challenge_Z4ExponentialCollapse : Prop :=
  ∀ {n : Nat}, 2 ≤ n →
    ∀ (S : Fin (2 ^ n * 2 ^ n) → Bool), (Z4Pow n).AP4Free S →
      subsetCard S ≤ 2 ^ (2 * n - 1) + n + 1

/-- Challenge 3B: Order-256 `(ℤ/4ℤ)^4` record lower witness `128` and tight bracket `[128, 133]`. -/
def Challenge_Z4Pow4RecordBracket : Prop :=
  (Z4Pow 4).LowerBound 128 ∧ (Z4Pow 4).UpperBound 133

/-- Challenge 3C: Sabatini 2026 Lemma 2.1 universal subgroup density transfer across all `k, G, H`. -/
def Challenge_SabatiniSubgroupTransfer : Prop :=
  ∀ {n m : Nat} (G : FinGroup n) (H : FinGroup m)
    (ι : Fin m → Fin n),
    (∀ x y, ι (H.mul x y) = G.mul (ι x) (ι y)) →
    (∀ x y, ι x = ι y → x = y) →
    ∀ {k M : Nat}, UpperBoundK H k M →
      ∀ S : Fin n → Bool, APkFree G k S → m * subsetCard S ≤ n * M

/-- Challenge 3D: Exact non-abelian Heisenberg optimum `α_3(Heis(3)) = α_3(𝔽_3^3) = 9`. -/
def Challenge_Heis3ExactNine : Prop :=
  ExactMaxK Heis3 3 9 ∧ ExactMaxK F3Cube 3 9

/-- Challenge 3E: Sabatini `H_0` obstruction on order-64 non-abelian `Twist2`. -/
def Challenge_Twist2H0Obstruction : Prop :=
  IsClass2 Twist2 ∧
  ¬ IsAbelian Twist2 ∧
  (∀ a b : Fin 8, twist2H0Embed (Twist2CenterH0.mul a b) = Twist2.mul (twist2H0Embed a) (twist2H0Embed b)) ∧
  (∀ a b : Fin 8, twist2H0Embed a = twist2H0Embed b → a = b) ∧
  (∀ z : Fin 64, IsCentral Twist2 z ↔ ∃ a : Fin 8, twist2H0Embed a = z) ∧
  (∀ x : Fin 64, ∃ a : Fin 8, twist2H0Embed a = Twist2.mul x x) ∧
  ExactMaxK Twist2CenterH0 4 8

/-- Challenge 4: Csajbók–Nagy 2026 Theorem 1.2 for EVERY `m ≥ 1` (`|A|^2 < 4m`)
    unified with the `k ≥ 4` additive-energy saturation lower bound. -/
def Challenge_CsajbokNagyDichotomy : Prop :=
  (∀ m : Nat, 1 ≤ m → ∃ A : List Nat, IsComplete3APFreeMod m A ∧ A.length * A.length < 4 * m) ∧
  (∀ (k N : Nat), 4 ≤ k → ∀ A : List Nat, IsMaximalAPFree k N A →
    (N - A.length) * (N - A.length) ≤
      16 * A.length * max (energyPQ 1 1 A) (energyPQ 2 1 A)) ∧
  ¬ IsComplete3APFreeMod 3 [0]

end PalomarFrontierChain
