-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Challenge Specification — Algebraic & Polynomial Obstruction Chain (Tracks 3, 6, 8)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-import, zero-Mathlib literal problem specifications for the Palomar Registry contract,
packaging three 2026 additive-combinatorics frontier theorems under standard Lean 4 axioms
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`):

1. **Karingula–Lovett (Sep 2026, `arXiv:2609.27044v1`, External Track 3):**
   Maximal slice rank (`≥ |G|`, and `≥ |G| - 1` on nontrivial progressions) for EVERY `k ≥ 4`
   arithmetic-progression tensor over EVERY finite abelian group `G` (including characteristic 2)
   and EVERY field `F`.

2. **Csajbók–Nagy (Jun 2026, `arXiv:2606.30186v1`, External Track 8):**
   Universal all-modulus cyclic 3-AP saturation bound `s_3(Z/mZ) < 2√m` (`|A|^2 < 4m`)
   for EVERY positive integer modulus `m ≥ 1`, plus the sharp `|A| = √m` infinite sequence
   at `m = 4^a`.

3. **Sabatini (Nov 2026, `arXiv:2611.14464v1`, External Track 6):**
   Exact even- & odd-order class-2 nilpotent Baer abelianization on `H_0 = G^2 Z(G)` preserving
   every `k`-term progression identically (`HasKAP (H_0, ·) k S ↔ HasKAP (H_0, ⊕) k S`) and
   transferring any abelian `k`-AP upper bound on `(H_0, ⊕)` to `|H_0| * |S| ≤ |G| * M`,
   plus zero-loss full-group Baer abelianization whenever every element of `G` has a square root.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarObstructionChain

/-! ## Part I. Karingula–Lovett Slice Rank of `k`-AP Tensors (`k ≥ 4`) -/

/-- Minimal constructive field structure. -/
class FieldLike (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

def finSum {F : Type} [FieldLike F] (n : Nat) (f : Fin n → F) : F :=
  (List.finRange n).foldr (fun x acc => FieldLike.add (f x) acc) FieldLike.zero

/-- Finite abelian group on `Fin N` (`N ≥ 1`). -/
structure FinAbelianGroup (N : Nat) where
  posN : 0 < N
  z : Fin N
  op : Fin N → Fin N → Fin N
  inv : Fin N → Fin N
  op_assoc : ∀ a b c : Fin N, op (op a b) c = op a (op b c)
  op_comm : ∀ a b : Fin N, op a b = op b a
  z_op : ∀ a : Fin N, op z a = a
  inv_op : ∀ a : Fin N, op (inv a) a = z

def FinAbelianGroup.smul {N : Nat} (G : FinAbelianGroup N) : Nat → Fin N → Fin N
  | 0, _ => G.z
  | m + 1, x => G.op x (smul G m x)

def FinAbelianGroup.IsKAP {N : Nat} (G : FinAbelianGroup N) (k : Nat) (x : Fin k → Fin N) : Prop :=
  ∃ a d : Fin N, ∀ i : Fin k, x i = G.op a (G.smul i.val d)

/-- A single slice of a `k`-tensor on `Fin N`: `f (x coord) * g x`, where `g` is independent of `coord`. -/
structure SliceTerm (F : Type) (N k : Nat) where
  coord : Fin k
  f : Fin N → F
  g : (Fin k → Fin N) → F
  indep : ∀ (x y : Fin k → Fin N), (∀ j : Fin k, j ≠ coord → x j = y j) → g x = g y

/-- A slice decomposition of `T : (Fin k → Fin N) → F` using `R` slices. -/
structure SliceDecomp (F : Type) [FieldLike F] (N k R : Nat) (T : (Fin k → Fin N) → F) where
  terms : Fin R → SliceTerm F N k
  eq_sum : ∀ x : Fin k → Fin N,
    T x = finSum R (fun t => FieldLike.mul ((terms t).f (x (terms t).coord)) ((terms t).g x))

/-- Challenge 1A: Maximal slice rank (`≥ N`) for every `k ≥ 4`, every finite abelian group `G` (`|G| = N`),
    every field `F`, and every `k`-AP-supported tensor nonzero on all `k`-APs. -/
def Challenge_KaringulaLovett_MaximalSliceRank : Prop :=
  ∀ (F : Type) [FieldLike F] [DecidableEq F] (N k R : Nat),
    4 ≤ k →
    ∀ (G : FinAbelianGroup N) (T : (Fin k → Fin N) → F),
      (∀ x, T x ≠ FieldLike.zero → G.IsKAP k x) →
      (∀ a d : Fin N, T (fun i => G.op a (G.smul i.val d)) ≠ FieldLike.zero) →
      SliceDecomp F N k R T →
      N ≤ R

/-- Challenge 1B: Nontrivial `k`-AP slice rank barrier (`≥ N - 1`) for every `k ≥ 4`. -/
def Challenge_KaringulaLovett_NontrivialKAP : Prop :=
  ∀ (F : Type) [FieldLike F] [DecidableEq F] (N k R : Nat),
    4 ≤ k →
    ∀ (G : FinAbelianGroup N) (T : (Fin k → Fin N) → F),
      (∀ x, T x ≠ FieldLike.zero → G.IsKAP k x) →
      (∀ a d : Fin N, d ≠ G.z → T (fun i => G.op a (G.smul i.val d)) ≠ FieldLike.zero) →
      SliceDecomp F N k R T →
      N - 1 ≤ R

/-! ## Part II. Csajbók–Nagy Universal All-`m` Cyclic 3-AP Saturation (`s_3(Z/mZ) < 2√m`) -/

/-- A proper 3-AP `(x, y, z)` modulo `m`: `x ≠ z` and `x + z ≡ 2y (mod m)`. -/
def Is3APMod (m x y z : Nat) : Prop :=
  x ≠ z ∧ (x + z) % m = (2 * y) % m

/-- A list `A` represents a complete (maximal / saturated) 3-AP-free subset of `Z/mZ`. -/
structure Complete3APFreeMod (m : Nat) (A : List Nat) : Prop where
  nodup : A.Nodup
  in_range : ∀ x ∈ A, x < m
  ap3_free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ Is3APMod m x y z
  complete : ∀ w : Nat, w < m → w ∉ A →
    ∃ x ∈ A, ∃ y ∈ A, Is3APMod m x y w ∨ Is3APMod m x w y ∨ Is3APMod m w x y

/-- Challenge 2A: For EVERY positive integer `m ≥ 1`, there exists a complete 3-AP-free subset
    `A ⊆ Z/mZ` with `|A|^2 < 4m` (i.e. `s_3(Z/mZ) < 2√m`). -/
def Challenge_CsajbokNagy_AllM_Cyclic3APSat : Prop :=
  ∀ m : Nat, 1 ≤ m →
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m

/-- Challenge 2B: Exact `√m` saturation subsequence at `m = 4^a` (`a ≥ 1`). -/
def Challenge_CsajbokNagy_Pow4ExactSqrt : Prop :=
  ∀ a : Nat, 1 ≤ a →
    ∃ A : List Nat, Complete3APFreeMod (4 ^ a) A ∧ A.length = 2 ^ a ∧ A.length * A.length = 4 ^ a

/-! ## Part III. Sabatini Class-2 Nilpotent Baer Abelianization & Subgroup Density Transfer -/

/-- Finite group on `Fin n` with explicit group axioms. -/
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

def subsetCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

def powG {n : Nat} (G : FinGroup n) (d : Fin n) : Nat → Fin n
  | 0 => G.one
  | j + 1 => G.mul (powG G d j) d

/-- General `k`-distinct-term right arithmetic progression `{a, a*d, ..., a*d^{k-1}}` in `G`. -/
def HasKAP {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∃ a d : Fin n,
    (∀ i j : Nat, i < j → j < k → G.mul a (powG G d i) ≠ G.mul a (powG G d j)) ∧
    (∀ j : Nat, j < k → S (G.mul a (powG G d j)) = true)

def KAPFree {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ¬ HasKAP G k S

def KAPUpperBound {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∀ S : Fin n → Bool, KAPFree G k S → subsetCard S ≤ M

def IsAbelian {n : Nat} (G : FinGroup n) : Prop :=
  ∀ a b : Fin n, G.mul a b = G.mul b a

def comm {n : Nat} (G : FinGroup n) (x y : Fin n) : Fin n :=
  G.mul (G.mul (G.mul x y) (G.inv x)) (G.inv y)

/-- `G` is nilpotent of class `≤ 2`: every commutator `[x, y]` lies in the center `Z(G)`. -/
def IsClass2Nilpotent {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y z : Fin n, G.mul (comm G x y) z = G.mul z (comm G x y)

def isCentralB {n : Nat} (G : FinGroup n) (z : Fin n) : Bool :=
  (List.finRange n).all fun w => G.mul z w == G.mul w z

def findRoot {n : Nat} (G : FinGroup n) (a : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun u => isCentralB G (G.mul (G.inv (G.mul u u)) a)

/-- Membership test for the canonical Sabatini subgroup `H_0 = G^2 Z(G)`. -/
def inH0 {n : Nat} (G : FinGroup n) (a : Fin n) : Bool :=
  (findRoot G a).isSome

def h0List {n : Nat} (G : FinGroup n) : List (Fin n) :=
  (List.finRange n).filter (inH0 G)

/-- Challenge 3A: For EVERY finite class-2 nilpotent group `G` (even or odd order!),
    there exists an ABELIAN Baer group `H0_baer` of order `|G^2 Z(G)|` such that every
    `k`-AP upper bound `M` on `H0_baer` transfers to `|G^2 Z(G)| * |S| ≤ |G| * M`
    for EVERY `k`-AP-free subset `S ⊆ G`. -/
def Challenge_Sabatini_Class2BaerTransfer : Prop :=
  ∀ (n : Nat) (G : FinGroup n), IsClass2Nilpotent G →
    ∃ H0_baer : FinGroup (h0List G).length,
      IsAbelian H0_baer ∧
      ∀ (k M : Nat), KAPUpperBound H0_baer k M →
        ∀ S : Fin n → Bool, KAPFree G k S →
          (h0List G).length * subsetCard S ≤ n * M

/-- Challenge 3B: Zero-loss odd-order / full-square-root Baer abelianization:
    whenever every element of a class-2 nilpotent group `G` has a square root,
    there exists an ABELIAN group `A` on `Fin n` with IDENTICAL `k`-APs for EVERY `k` and `S`! -/
def Challenge_Sabatini_OddClass2ExactMax : Prop :=
  ∀ (n : Nat) (G : FinGroup n), IsClass2Nilpotent G →
    (∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) →
    ∃ A : FinGroup n, IsAbelian A ∧ ∀ (k : Nat) (S : Fin n → Bool), HasKAP G k S ↔ HasKAP A k S

end PalomarObstructionChain
