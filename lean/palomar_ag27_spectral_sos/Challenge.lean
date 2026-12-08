-- SPDX-License-Identifier: Apache-2.0

/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_ag27_spectral_sos/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains literal self-contained definitions and 4 target theorem propositions for the
`AG27` / Paper 19 Four-Link Frontier Chain (Walsh–Hoffman Folded-Cube Collapse,
Projective Hyperplane Double-Counting, Super-Critical Full-Localizing Lasserre, and
2D Phase Diagram):
  1. `Target_Walsh_Hoffman_Folded_Cube`:
     Universal Walsh–Hoffman odd-cycle spectral bound (`∀ n r ≥ 1`: `4 r |A| ≤ (2r - 1) 2^n`),
     exact folded 7-cube bounds `22 ≤ α(□_7) ≤ 26`, and exact macroscopic `Ω(4^n/n)`
     deficit arithmetic at `n = 6, 7, 10` (`1958, 7488, 477332`).
  2. `Target_Z4Pow5_428_Witness_And_Projective`:
     Exact 32-fiber affine-subspace witness of size `428` in `(ℤ/4ℤ)^5` verified 4-AP-free,
     plus projective hyperplane double-counting `15 h ≤ 31 · 11 ⇒ h ≤ 22` tightening `α_4((ℤ/4ℤ)^5) ≤ 488`.
  3. `Target_SuperCritical_CeilRoot_And_Twin3`:
     Constructive exact integer ceiling `k`-th root `ceilKthRoot_spec` (`∀ k ≥ 1, N`) and
     complete 3-candidate twin-completion list `kapTwin3_complete` for 3-APs (including
     the exact boundary `v = 4 u` case `[0, 2]` for `(u = 1, v = 4)`).
  4. `Target_Localizing_ZeroRow_And_Phase_Regimes`:
     Exact algebraic zero-row localizing identity `(k - 1) μ(I ∪ J) - ∑_{u ∈ e} μ(I ∪ J ∪ {u}) = 0`
     for every `(k - 1)`-subset `I ⊂ e` of a `k`-AP `e`, plus exact 3-regime super-critical
     exponent clearance (`0 heavy: 2 ≤ E`, `1 heavy: k ≤ E`, `2 heavy: 2k ≤ E`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG27SpectralSoS

/-! ## Part 1. Walsh–Hoffman Odd-Cycle Spectral Bound & Folded 7-Cube -/

def sumInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumInt f xs

def parityDot (n x y : Nat) : Bool :=
  match n with
  | 0 => false
  | k + 1 => xor (x.testBit k && y.testBit k) (parityDot k x y)

def walshSign (n x y : Nat) : Int :=
  if parityDot n x y then -1 else 1

def walshHat (n : Nat) (A : Fin (2 ^ n) → Bool) (χ : Fin (2 ^ n)) : Int :=
  sumInt (fun x : Fin (2 ^ n) => if A x then walshSign n χ.val x.val else 0) (List.finRange (2 ^ n))

def cardFin {m : Nat} (A : Fin m → Bool) : Nat :=
  ((List.finRange m).filter (fun x => A x)).length

def avoidsDir (n : Nat) (A : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n)) : Bool :=
  (List.finRange (2 ^ n)).all (fun x =>
    if A x then
      if h : (x.val ^^^ d.val) < 2 ^ n then !(A ⟨x.val ^^^ d.val, h⟩) else true
    else true)

def xorList {n : Nat} (L : List (Fin (2 ^ n))) : Nat :=
  L.foldl (fun acc d => acc ^^^ d.val) 0

def popcount6 (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
  (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0)

def foldedCube7Gens : List (Fin 64) :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩,
   ⟨16, by decide⟩, ⟨32, by decide⟩, ⟨63, by decide⟩]

def foldedCube7Witness22 : Fin 64 → Bool := fun x =>
  let w := popcount6 x.val
  decide (w = 0 ∨ w = 2 ∨ w = 5)

def Target_Walsh_Hoffman_Folded_Cube : Prop :=
  (∀ (n r : Nat), 1 ≤ r → ∀ (A : Fin (2 ^ n) → Bool) (L : List (Fin (2 ^ n))),
    L.length = 2 * r + 1 →
    (∀ d ∈ L, avoidsDir n A d = true) →
    xorList L = 0 →
    4 * r * cardFin A ≤ (2 * r - 1) * 2 ^ n) ∧
  ((∀ d ∈ foldedCube7Gens, avoidsDir 6 foldedCube7Witness22 d = true) ∧
   cardFin foldedCube7Witness22 = 22) ∧
  (∀ A : Fin 64 → Bool,
    (∀ d ∈ foldedCube7Gens, avoidsDir 6 A d = true) → cardFin A ≤ 26) ∧
  (49 * 32 + (64 - 49) * ((5 * 64) / 12) = 1958 ∧
   64 * 64 + (128 - 64) * ((5 * 128) / 12) = 7488 ∧
   121 * 512 + (1024 - 121) * ((9 * 1024) / 20) = 477332)

/-! ## Part 2. Exact 428-Element Affine-Fiber Witness in `(ℤ/4ℤ)^5` & Projective Ceiling -/

def fiberSpec428 (c : Fin 32) : Nat × Nat × Nat × Bool :=
  match c.val with
  |  0 => (21,  0,  0, true)
  |  1 => ( 2, 24,  0, false)
  |  2 => ( 7, 25,  0, false)
  |  3 => (28,  0,  0, true)
  |  4 => (11,  0,  0, true)
  |  5 => (30,  0,  0, true)
  |  6 => (15,  0,  0, true)
  |  7 => (26,  0,  0, true)
  |  8 => (13,  0,  0, true)
  |  9 => ( 2,  4, 16, false)
  | 10 => ( 7,  8, 16, false)
  | 11 => (16,  0,  0, true)
  | 12 => ( 2,  0,  0, true)
  | 13 => ( 3,  0,  0, true)
  | 14 => ( 6,  0,  0, true)
  | 15 => ( 3,  4,  0, false)
  | 16 => ( 4,  0,  0, true)
  | 17 => ( 3,  4, 24, false)
  | 18 => ( 2,  0,  0, true)
  | 19 => ( 1,  0,  0, true)
  | 20 => (19,  0,  0, true)
  | 21 => (10,  0,  0, true)
  | 22 => (23,  0,  0, true)
  | 23 => (14,  0,  0, true)
  | 24 => (25,  0,  0, true)
  | 25 => ( 7, 18,  0, false)
  | 26 => ( 7,  8,  0, false)
  | 27 => ( 8,  0,  0, true)
  | 28 => ( 4, 27,  0, false)
  | 29 => (18,  0,  0, true)
  | 30 => (27,  0,  0, true)
  |  _ => (22,  0,  0, true)

def z4Pow5Add (a b : Nat) : Nat :=
  let c1 := a / 32; let v1 := a % 32
  let c2 := b / 32; let v2 := b % 32
  ((c1 ^^^ c2) * 32) + ((v1 ^^^ v2) ^^^ (c1 &&& c2))

def witness428 (x : Fin 1024) : Bool :=
  let c : Fin 32 := ⟨x.val / 32, by omega⟩
  let v := x.val % 32
  let (p1, p2, p3, b1) := fiberSpec428 c
  (parityDot 5 p1 v == b1) && !(parityDot 5 p2 v) && !(parityDot 5 p3 v)

def is4APFreeZ4Pow5 (S : Fin 1024 → Bool) : Prop :=
  ∀ (a g : Fin 1024),
    let a1 := z4Pow5Add a.val g.val
    let a2 := z4Pow5Add a1 g.val
    let a3 := z4Pow5Add a2 g.val
    g.val ≠ 0 →
    (h1 : a1 < 1024) → (h2 : a2 < 1024) → (h3 : a3 < 1024) →
    a.val ≠ a2 →
    ¬(S a = true ∧ S ⟨a1, h1⟩ = true ∧ S ⟨a2, h2⟩ = true ∧ S ⟨a3, h3⟩ = true)

def Target_Z4Pow5_428_Witness_And_Projective : Prop :=
  (is4APFreeZ4Pow5 witness428 ∧ cardFin witness428 = 428) ∧
  (∀ h : Nat, 15 * h ≤ 31 * 11 → h ≤ 22 ∧ h * 16 + (32 - h) * 12 ≤ 472) ∧
  (22 * 16 + 10 * 12 + 2 = 474 ∧ 474 < 488 ∧ 488 < 492)

/-! ## Part 3. Constructive Ceiling `k`-th Root & Complete `k = 3` Twin Completion -/

def ceilKthRootAux (k N : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur => if N ≤ cur ^ k then cur else ceilKthRootAux k N fuel (cur + 1)

def ceilKthRoot (k N : Nat) : Nat :=
  ceilKthRootAux k N N 1

def kapTwin3 (u v : Nat) : List (List Nat) :=
  if u < v then
    (if (u + 2 * v) % 3 = 0 ∧ u < 4 * v then [[(u + 2 * v) / 3, (4 * v - u) / 3]] else []) ++
    (if (2 * u + v) % 3 = 0 then [[(2 * u + v) / 3, (u + 2 * v) / 3]] else []) ++
    (if (4 * u - v) % 3 = 0 ∧ v ≤ 4 * u then [[(4 * u - v) / 3, (2 * u + v) / 3]] else [])
  else []

def is3APTriple (a b c : Nat) : Prop :=
  a < b ∧ b < c ∧ a + c = 2 * b

def forms3APWith (x j0 j1 : Nat) : Prop :=
  (x < j0 ∧ is3APTriple x j0 j1) ∨
  (j0 < x ∧ x < j1 ∧ is3APTriple j0 x j1) ∨
  (j1 < x ∧ is3APTriple j0 j1 x)

def Target_SuperCritical_CeilRoot_And_Twin3 : Prop :=
  (∀ k N : Nat, 1 ≤ k →
    1 ≤ ceilKthRoot k N ∧ N ≤ (ceilKthRoot k N) ^ k ∧
    (1 ≤ N → (ceilKthRoot k N - 1) ^ k < N)) ∧
  (∀ u v j0 j1 : Nat, u < v → j0 < j1 →
    forms3APWith u j0 j1 → forms3APWith v j0 j1 →
    [j0, j1] ∈ kapTwin3 u v) ∧
  (∀ u v : Nat, (kapTwin3 u v).length ≤ 3)

/-! ## Part 4. Localizing Zero-Row Identity & 3-Regime Super-Critical Exponent Clearance -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: as => if x < a then x :: a :: as else if x = a then a :: as else a :: insertSorted x as

def Target_Localizing_ZeroRow_And_Phase_Regimes : Prop :=
  (∀ (k : Nat) (e U : List Nat) (w : Nat) (μ : List Nat → Int),
    3 ≤ k → e.Nodup → e.length = k → w ∈ e →
    (∀ u ∈ e, u = w ∨ u ∈ U) →
    (∀ u ∈ e, u ∈ U → insertSorted u U = U) →
    μ (insertSorted w U) = 0 →
    ((k : Int) - 1) * μ U - sumInt (fun u => μ (insertSorted u U)) e = 0) ∧
  (∀ (k a b c E : Nat), 3 ≤ k → c ≤ a → c ≤ b → a ≤ k → b ≤ k → a + b = E + 2 * c →
    (a - c) + (b - c) = E ∧
    (1 ≤ a - c ∧ 1 ≤ b - c → 2 ≤ E) ∧
    (b - c = k ∨ (b - c = k - 1 ∧ a - c = 1) → k ≤ E) ∧
    (b - c = k ∧ a - c = k → 2 * k ≤ E))

end PalomarAG27SpectralSoS
