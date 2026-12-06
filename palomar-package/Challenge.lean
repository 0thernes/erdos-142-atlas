/-!
# Palomar Zero-Import Challenge Specification (`palomar-package/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains the literal self-contained mathematical definitions and 7 target theorem
propositions for:
  Part A — Karingula–Lovett (2026, arXiv:2609.27044v1) All-k>=4 All-Field Slice-Rank Barrier
           and Sharp k=3 vs k=4 Contrast on F_3^2 (7 < 9).
  Part B — Universal Prime-Step Bounded-Difference Exact Theorem (beta_p(1..p-1) = (p-1)/p),
           Two-Digit Prime-Base Cantor Lifting (beta_p(1..p^2-1) >= (p-1)^2/p^2),
           and World-First k=7 Bounded-Difference Ladder (beta_7(7) = 37/49 spike & beta_7(9..48) = 36/49).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarErdos142V22

/-! ## Part A. Fields, Finite Abelian Groups, k-AP Tensors, and Slice Rank -/

structure FieldLaw (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

def fSum {F : Type} (FL : FieldLaw F) {m : Nat} (g : Fin m → F) : F :=
  ((List.finRange m).map g).foldr FL.add FL.zero

structure FinAbelian (N : Nat) where
  zero : Fin N
  add : Fin N → Fin N → Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

def gSub {N : Nat} (G : FinAbelian N) (a b : Fin N) : Fin N := G.add a (G.neg b)

def smulG {N : Nat} (G : FinAbelian N) : Nat → Fin N → Fin N
  | 0, _ => G.zero
  | m + 1, x => G.add (smulG G m x) x

def apTerm {N : Nat} (G : FinAbelian N) (x0 x1 : Fin N) (j : Nat) : Fin N :=
  G.add x0 (smulG G j (gSub G x1 x0))

def IsKAPTuple {N : Nat} (G : FinAbelian N) (k : Nat) (hk : 2 ≤ k) (xs : Fin k → Fin N) : Prop :=
  ∀ j : Fin k, xs j = apTerm G (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩) j.val

def mkAPTuple {N : Nat} (G : FinAbelian N) (k : Nat) (x0 x1 : Fin N) : Fin k → Fin N :=
  fun j => apTerm G x0 x1 j.val

structure Slice (F : Type) (k N : Nat) where
  mode : Fin k
  u : Fin N → F
  g : (Fin k → Fin N) → F
  indep : ∀ (xs : Fin k → Fin N) (y : Fin N), g (fun j => if j = mode then y else xs j) = g xs

def evalSlice {F : Type} (FL : FieldLaw F) {k N : Nat} (s : Slice F k N) (xs : Fin k → Fin N) : F :=
  FL.mul (s.u (xs s.mode)) (s.g xs)

structure SliceDecomp {F : Type} (FL : FieldLaw F) {k N : Nat} (T : (Fin k → Fin N) → F) (r : Nat) where
  slices : Fin r → Slice F k N
  eq_sum : ∀ xs : Fin k → Fin N, T xs = fSum FL (fun t => evalSlice FL (slices t) xs)

def fieldF3 : FieldLaw (Fin 3) where
  zero := 0
  one := 1
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := a
  one_ne_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide

def groupF3Sq : FinAbelian 9 where
  zero := 0
  add x y := ⟨3 * ((x.val / 3 + y.val / 3) % 3) + ((x.val % 3 + y.val % 3) % 3), by omega⟩
  neg x := ⟨3 * ((3 - x.val / 3) % 3) + ((3 - x.val % 3) % 3), by omega⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

def f3Sq_3ap_tensor (xs : Fin 3 → Fin 9) : Fin 3 :=
  let x := xs 0; let y := xs 1; let z := xs 2
  if (x.val / 3 + y.val / 3 + z.val / 3) % 3 == 0 && (x.val % 3 + y.val % 3 + z.val % 3) % 3 == 0
  then 1 else 0

/-- Challenge 1 (Karingula–Lovett 2026): Maximal slice rank `r ≥ N` for ALL `k ≥ 4`, ALL fields `F`, ALL abelian `G`. -/
def Challenge_KaringulaLovettMaximal : Prop :=
  ∀ {F : Type} [DecidableEq F] (FL : FieldLaw F) {k N r : Nat},
    ∀ (hk : 4 ≤ k), 1 ≤ N → ∀ (G : FinAbelian N) (T : (Fin k → Fin N) → F),
      (∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero) →
      (∀ x0 d : Fin N, T (mkAPTuple G k x0 (G.add x0 d)) ≠ FL.zero) →
      SliceDecomp FL T r → N ≤ r

/-- Challenge 2 (Karingula–Lovett 2026): Distinct-support `k`-AP barrier `r ≥ N - 1` on torsion-free-step abelian `G`. -/
def Challenge_KaringulaLovettDistinct : Prop :=
  ∀ {F : Type} [DecidableEq F] (FL : FieldLaw F) {k N r : Nat},
    ∀ (hk : 4 ≤ k), 1 ≤ N → ∀ (G : FinAbelian N),
      (∀ d : Fin N, d ≠ G.zero → ∀ i j : Fin k, i ≠ j → smulG G i.val d ≠ smulG G j.val d) →
      ∀ (T : (Fin k → Fin N) → F),
        (∀ xs, ¬ IsKAPTuple G k (by omega) xs → T xs = FL.zero) →
        (∀ xs, IsKAPTuple G k (by omega) xs → (∀ i j : Fin k, i ≠ j → xs i ≠ xs j) → T xs ≠ FL.zero) →
        SliceDecomp FL T r → N - 1 ≤ r

/-- Challenge 3: Sharp `k=3` vs `k=4` slice-rank contrast on `F_3^2` (`7 < 9`). -/
def Challenge_F3SqContrast : Prop :=
  (∃ _ : SliceDecomp fieldF3 f3Sq_3ap_tensor 7, True) ∧
  (∀ (T4 : (Fin 4 → Fin 9) → Fin 3) (r : Nat),
    (∀ xs, ¬ IsKAPTuple groupF3Sq 4 (by decide) xs → T4 xs = fieldF3.zero) →
    (∀ x0 d : Fin 9, T4 (mkAPTuple groupF3Sq 4 x0 (groupF3Sq.add x0 d)) ≠ fieldF3.zero) →
    SliceDecomp fieldF3 T4 r → 9 ≤ r) ∧
  (7 < 9)

/-! ## Part B. Bounded-Difference Cutoff Densities, Prime-Step Exactness & `k = 7` Ladder -/

def Admissible (k D : Nat) (w : List Bool) : Prop :=
  ∀ start d : Nat, 0 < d → d ≤ D → ¬ (∀ j : Fin k, w[start + j.val * d]? = some true)

def IsDensity (k D a b : Nat) : Prop :=
  0 < b ∧ ∀ t : Nat, 0 < t → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (∀ w : List Bool, w.length = n → Admissible k D w →
      t * (b * w.count true) ≤ t * (a * n) + b * n) ∧
    (∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      t * (a * n) ≤ t * (b * w.count true) + b * n)

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 1 ≤ d → d < p → Nat.gcd d p = 1

/-- Challenge 4: Universal prime-step exact theorem `beta_p(D) = (p-1)/p` for ALL primes `p` and `1 <= D < p`. -/
def Challenge_PrimeStepExact : Prop :=
  ∀ p D : Nat, IsPrime p → 1 ≤ D → D < p → IsDensity p D (p - 1) p

/-- Challenge 5: Universal two-digit prime-base Cantor lower bound `beta_p(D) >= (p-1)^2/p^2` for ALL `D < p^2`. -/
def Challenge_PrimeSqCantorLower : Prop :=
  ∀ p D : Nat, IsPrime p → D < p * p → ∀ n : Nat,
    ∃ w : List Bool, w.length = n ∧ Admissible p D w ∧
      (p - 1) * (p - 1) * n ≤ (p * p) * w.count true + (p * p) * ((p - 1) * (p - 1))

/-- Challenge 6: `k=7, D=7` period-49 Roth-escape witness (`37/49 > 36/49`) with exact step-8 escape. -/
def Challenge_K7D7RothSpike : Prop :=
  (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Admissible 7 7 w ∧ 37 * n ≤ 49 * w.count true + 49 * 37) ∧
  ((∀ w : List Bool, Admissible 7 7 w → 49 * w.count true ≤ 37 * w.length + 247) →
    IsDensity 7 7 37 49) ∧
  (36 * 49 < 37 * 49)

/-- Challenge 7: Exact 40-cutoff monotonicity closure `beta_7(9..48) = 36/49` from single `D=9` upper proof. -/
def Challenge_K7D9ToD48Closure : Prop :=
  (∀ w : List Bool, Admissible 7 9 w → 49 * w.count true ≤ 36 * w.length + 288) →
  ∀ D : Nat, 9 ≤ D → D ≤ 48 → IsDensity 7 D 36 49

end PalomarErdos142V22
