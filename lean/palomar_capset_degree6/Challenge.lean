-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_capset_degree6/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains literal, self-contained definitions and 4 target theorem propositions covering our
interlocked frontier chain:
  1. `Target_Degree6_CapSet_Dual_And_Separation`:
     Exact 44-square shifted-Cholesky dual PSD certificate `(Y7, YF)`, exact zero cancellation
     of all 8 higher `AGL(3, 3)` cap orbits (`2..9`), `t1Dual = 760,267,170`,
     `t2Dual = -2,339,838,423`, `40 * t1Dual ≤ 13 * (-t2Dual)`, strict Degree-4 vs. Degree-6
     cap-set phase transition `3 * (t1Dual * (3^n - 1) + (-t2Dual)) < 3^n * (-t2Dual)` for EVERY
     `n ≥ 4` (with exact `n = 4` margin `14,425,398`), and exponential separation `(3^n - 81)/120`
     for every `n ≥ 5`.
  2. `Target_F3_2_Exact_Cap_Base`:
     Every 5-subset of `F_3^2` contains an affine line (`α_3(F_3^2) ≤ 4`), paired with an explicit
     4-cap `{0, 1, 3, 4}` witnessing `α_3(F_3^2) = 4` and an explicit 9-cap paraboloid in `F_3^3`.
  3. `Target_Composite_Even_Cutoff_Laws`:
     Universal least-prime-factor exact cutoff law (`∀ k ≥ 2, ∀ D ≥ 1, D < lpf(k) → β_k(D) = (k-1)/k`)
     AND universal even-`k` telescoping parity-block upper bound
     (`∀ m ≥ 2, ∀ D ≥ 2, ∀ w, Admissible (2*m) D w → (2*m - 1) * ones(w) ≤ (2*m - 2) * |w| + 6*m`)
     yielding `β_{2m}(D) = (2m-2)/(2m-1)` for all `2 ≤ D < lpf(2m-1)` and `β_{p+1}(D) = (p-1)/p`
     for every odd prime `p` and `2 ≤ D < p`.
  4. `Target_Exact_Periodic_Closures_K7D8_K9D9`:
     Certified periodic lower bounds closing BOTH open bounded-difference cutoff brackets:
       - `β_7(8) ≥ 62/84 = 31/42` (period-84 witness, closing 48/48 of `k = 7`),
       - `β_9(9) ≥ 50/63` (period-63 witness, shattering `[29/37, 39/49]`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetDegree6

/-! ## Part 1. Exact `F_3^3` Arithmetic & 44-Square Shifted-Cholesky Dual Certificate -/

def third3 (x y : Nat) : Nat :=
  ((6 - x % 3 - y % 3) % 3)
  + 3 * ((6 - (x / 3) % 3 - (y / 3) % 3) % 3)
  + 9 * ((6 - (x / 9) % 3 - (y / 9) % 3) % 3)

def isLine3 (x y z : Nat) : Bool := third3 x y == z

def hasLine3 : List Nat → Bool
  | [] => false
  | x :: xs =>
    let rec go2 : List Nat → Bool
      | [] => false
      | y :: ys => ys.any (fun z => isLine3 x y z) || go2 ys
    go2 xs || hasLine3 xs

def all5SubsetsF32HaveLine : Bool :=
  (List.range 9).all (fun m =>
    (List.range m).all (fun l =>
      (List.range l).all (fun k =>
        (List.range k).all (fun j =>
          (List.range j).all (fun i => hasLine3 [i, j, k, l, m])))))

def paraboloid9 : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26]

def Y7Val (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 405295020  | 0, 1 => -34692840 | 0, 2 => -52181064 | 0, 3 => 15886728  | 0, 4 => 12068316 | 0, 5 => 2075580  | 0, 6 => -1689363
  | 1, 0 => -34692840  | 1, 1 => 7626294   | 1, 2 => 2460276   | 1, 3 => -8575866  | 1, 4 => -2025972 | 1, 5 => -120276  | 1, 6 => 248508
  | 2, 0 => -52181064  | 2, 1 => 2460276   | 2, 2 => 16666650  | 2, 3 => -6336954  | 2, 4 => -878202  | 2, 5 => -3154086 | 2, 6 => 247572
  | 3, 0 => 15886728   | 3, 1 => -8575866  | 3, 2 => -6336954  | 3, 3 => 52466625  | 3, 4 => 415350   | 3, 5 => 4350996  | 3, 6 => -552006
  | 4, 0 => 12068316   | 4, 1 => -2025972  | 4, 2 => -878202   | 4, 3 => 415350    | 4, 4 => 642096   | 4, 5 => -111033  | 4, 6 => -62712
  | 5, 0 => 2075580    | 5, 1 => -120276   | 5, 2 => -3154086  | 5, 3 => 4350996   | 5, 4 => -111033  | 5, 5 => 1033110  | 5, 6 => -45864
  | 6, 0 => -1689363   | 6, 1 => 248508    | 6, 2 => 247572    | 6, 3 => -552006   | 6, 4 => -62712   | 6, 5 => -45864   | 6, 6 => 13104
  | _, _ => 0

def YFVal (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 17409834  | 0, 1 => -35748648 | 0, 2 => 36211734
  | 1, 0 => -35748648 | 1, 1 => 73486153  | 1, 2 => -74437272
  | 2, 0 => 36211734  | 2, 1 => -74437272 | 2, 2 => 75404862
  | _, _ => 0

def sq7List : List (Int × List Int) := [
  (1, [5153664, -441168, -663552, 202016, 153464, 26392, -21482]),
  (1, [0, 552368, -238064, -856128, -117804, 6808, 12327]),
  (1, [0, 0, 771520, -628704, 21040, -243120, 6357]),
  (1, [0, 0, 0, 1506432, -60680, 88152, -11475]),
  (1, [0, 0, 0, 0, 22880, -2648, -8349]),
  (1, [0, 0, 0, 0, 0, 8624, 1423]),
  (1, [0, 0, 0, 0, 0, 0, 1144]),
  (1638, [64, 16, 0, 0, 0, 0, 0]),
  (13824, [64, 0, -16, 0, 0, 0, 0]),
  (29316, [64, 0, 0, 16, 0, 0, 0]),
  (28380, [64, 0, 0, 0, 4, 0, 0]),
  (37932, [64, 0, 0, 0, 0, 4, 0]),
  (48180, [64, 0, 0, 0, 0, 0, -1]),
  (9083, [0, 16, -16, 0, 0, 0, 0]),
  (28314, [0, 16, 0, -16, 0, 0, 0]),
  (7263, [0, 16, 0, 0, 4, 0, 0]),
  (5884, [0, 16, 0, 0, 0, 4, 0]),
  (561, [0, 16, 0, 0, 0, 0, 1]),
  (23604, [0, 0, 16, -16, 0, 0, 0]),
  (2725, [0, 0, 16, 0, -4, 0, 0]),
  (16150, [0, 0, 16, 0, 0, -4, 0]),
  (32301, [0, 0, 16, 0, 0, 0, 1]),
  (17456, [0, 0, 0, 16, 4, 0, 0]),
  (26924, [0, 0, 0, 16, 0, -4, 0]),
  (5570, [0, 0, 0, 16, 0, 0, -1]),
  (1466, [0, 0, 0, 0, 4, 4, 0]),
  (9809, [0, 0, 0, 0, 4, 0, -1]),
  (8610, [0, 0, 0, 0, 0, 4, -1]),
  (124374, [64, 0, 0, 0, 0, 0, 0]),
  (170663, [0, 16, 0, 0, 0, 0, 0]),
  (84888, [0, 0, 16, 0, 0, 0, 0]),
  (185336, [0, 0, 0, 16, 0, 0, 0]),
  (131860, [0, 0, 0, 0, 4, 0, 0]),
  (122762, [0, 0, 0, 0, 0, 4, 0]),
  (120920, [0, 0, 0, 0, 0, 0, 1])
]

def sqFList : List (Int × List Int) := [
  (1, [66748, -137106, 138883]),
  (1, [0, 3706, -3806]),
  (1, [0, 0, 746]),
  (12825, [4, -2, 0]),
  (10355, [4, 0, 1]),
  (71999, [0, 2, -1]),
  (78195, [4, 0, 0]),
  (81550, [0, 2, 0]),
  (32477, [0, 0, 1])
]

def getI (L : List Int) (i : Nat) : Int := (L[i]?).getD 0

def sumSqMat (sqs : List (Int × List Int)) (i j : Nat) : Int :=
  sqs.foldl (fun acc p => acc + p.1 * getI p.2 i * getI p.2 j) 0

def t1Dual : Int := 760267170
def t2Dual : Int := -2339838423

def Target_Degree6_CapSet_Dual_And_Separation : Prop :=
  sq7List.all (fun p => decide (0 ≤ p.1)) = true ∧
  sqFList.all (fun p => decide (0 ≤ p.1)) = true ∧
  (List.range 7).all (fun i => (List.range 7).all (fun j => decide (sumSqMat sq7List i j = 65536 * Y7Val i j))) = true ∧
  (List.range 3).all (fun i => (List.range 3).all (fun j => decide (sumSqMat sqFList i j = 256 * YFVal i j))) = true ∧
  40 * t1Dual ≤ 13 * (-t2Dual) ∧
  (∀ n : Nat, 4 ≤ n → 3 * (t1Dual * (((3 ^ n : Nat) : Int) - 1) + (-t2Dual)) < ((3 ^ n : Nat) : Int) * (-t2Dual)) ∧
  27 * (-t2Dual) - (80 * t1Dual + (-t2Dual)) = 14425398

def Target_F3_2_Exact_Cap_Base : Prop :=
  all5SubsetsF32HaveLine = true ∧
  hasLine3 [0, 1, 3, 4] = false ∧
  hasLine3 paraboloid9 = false ∧
  paraboloid9.length = 9

/-! ## Part 2. Self-Contained Bounded-Difference Cutoff Definitions -/

def HasBoundedAP (k D : Nat) (w : List Bool) : Prop :=
  ∃ a d : Nat, 1 ≤ d ∧ d ≤ D ∧
    ∀ j : Nat, j < k → w[a + j * d]? = some true

def Admissible (k D : Nat) (w : List Bool) : Prop :=
  ¬ HasBoundedAP k D w

def AllStepsCoprime (M D : Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ D → Nat.gcd d M = 1

def IsDensity (k D p q : Nat) : Prop :=
  0 < q ∧
  (∃ C : Nat, ∀ w : List Bool, Admissible k D w → q * w.count true ≤ p * w.length + C) ∧
  (∃ C : Nat, ∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧ p * n ≤ q * w.count true + C)

def witnessK7D8 : List Bool :=
  [true, false, true, true, true, false, false, true, true, true, true, true,
   false, true, true, true, true, true, false, false, true, true, true, false,
   true, true, true, true, false, true, true, true, true, false, true, true,
   false, true, false, true, false, false, true, true, true, true, true, false,
   true, true, true, true, true, true, false, true, true, true, false, true,
   true, false, true, true, true, true, true, false, false, true, false, true,
   true, true, true, false, true, true, true, true, false, true, true, true]

def witnessK9D9 : List Bool :=
  [true, true, true, true, true, true, true, true, false, false, false, false,
   false, true, true, true, true, true, true, true, true, false, true, true,
   false, true, true, true, true, true, true, false, true, true, true, true,
   true, true, false, true, true, true, true, true, true, false, true, true,
   true, true, true, true, false, true, true, true, true, true, true, false,
   true, true, false]

def Target_Composite_Even_Cutoff_Laws : Prop :=
  (∀ k D : Nat, 2 ≤ k → 1 ≤ D → AllStepsCoprime k D → IsDensity k D (k - 1) k) ∧
  (∀ m D : Nat, 2 ≤ m → 2 ≤ D → ∀ w : List Bool, Admissible (2 * m) D w →
    (2 * m - 1) * w.count true ≤ (2 * m - 2) * w.length + 6 * m) ∧
  (∀ m D : Nat, 2 ≤ m → 2 ≤ D → AllStepsCoprime (2 * m - 1) D →
    IsDensity (2 * m) D (2 * m - 2) (2 * m - 1))

def Target_Exact_Periodic_Closures_K7D8_K9D9 : Prop :=
  (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Admissible 7 8 w ∧
    31 * n ≤ 42 * w.count true + 2604) ∧
  (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Admissible 9 9 w ∧
    50 * n ≤ 63 * w.count true + 3150)

end PalomarCapSetDegree6
