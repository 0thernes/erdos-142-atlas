import ExtraspecialExactArfWitt

/-!
# Universal Odd-Order Class-2 Nilpotent All-`k` Baer Hypergraph Isomorphism & `p = 2` Arf–Witt Product Rigidity

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`, with algebraic core in `[propext, Quot.sound]`)
Lean 4.35.0 formalization resolving **Paper 10 Open Problem 6.1** (the exact `p = 2` vs.
odd-order dichotomy for `k`-AP hypergraphs of nilpotency class-2 finite groups):

## Main Machine-Checked Theorems

1. **Universal All-`k` Baer Hypergraph Isomorphism (`baerGroup`, `baerGroup_comm`,
   `baer_hasKAP_iff_all_k`, `baer_ap3_iff`, `baer_ap4_iff`):**
   For EVERY finite nilpotency class-2 group `G : FinGroup n` whose commutator subgroup
   admits central halving (`HasCentralHalving G half` — in particular EVERY class-2 group
   of odd commutator exponent `2m + 1` via `z ↦ z^{m+1}`, `odd_commutator_exponent_halving`):
   - The Baer circle operation `x ⊕ y := x · y · [y, x]^{1/2}` makes `(Fin n, ⊕, 1, inv)`
     a genuine **abelian** `FinGroup n`.
   - The identity map `x ↦ x` is a **literal hypergraph isomorphism** `H_k(G, ·) = H_k(G, ⊕)`
     preserving EVERY `k`-AP for EVERY `k : Nat` (`k ≥ 3`), giving **zero-loss transfer**
     of `α_k`, saturation `s_k`, and every Lasserre/SoS relaxation `L_r^+` between `(G, ·)`
     and `(G, ⊕)`!

2. **All-Odd-Prime Extraspecial Baer Isomorphism (`oddHeisGroup`, `oddHeis_baer_iso_vec`,
   `oddHeis_hasKAP_iff_vec`):**
   For EVERY odd modulus `p = 2h + 1 ≥ 3` and EVERY `d ≥ 1`, constructs the non-abelian
   Heisenberg / extraspecial group `p_+^{1+2d}` of order `p^{2d+1}` and proves that its
   Baer abelian group is explicitly group-isomorphic to `(Z / pZ)^{2d+1}` via the quadratic
   shear `(x, y, z) ↦ (x, y, z - (h + 1)⟨x, y⟩ mod p)`. Hence for EVERY odd `p ≥ 3`,
   `d ≥ 1`, and `k : Nat`:
   $$H_k\bigl(p_+^{1+2d}\bigr) \;\cong\; H_k\bigl((\mathbb{Z}/p\mathbb{Z})^{2d+1}\bigr),
     \qquad \alpha_k\bigl(p_+^{1+2d}\bigr) = \alpha_k\bigl((\mathbb{Z}/p\mathbb{Z})^{2d+1}\bigr).$$

3. **Exponent-9 Extraspecial `3_-^{1+2}` Baer Isomorphism (`extraspecial3Minus_baer_iso_Z9xZ3`):**
   Constructs `3_-^{1+2} = ⟨a, b | a^9 = b^3 = 1, b a b⁻¹ = a^4⟩` (order 27, exponent 9),
   proves it is non-abelian class 2, and proves `H_k(3_-^{1+2}) ≅ H_k(Z_9 × Z_3)` for ALL
   `k : Nat` (explaining the exact `279`-triple / `α_3 = 8` coincidence vs `Heis(3) = 9`!).

4. **Sharp `p = 2` Contrast: Exact All-`(d, r)` Arf–Witt Product Law & Cross-Slice Rigidity
   (`extraspecial_z2r_ap4_exact`, `extraspecial_z2r_arf_witt_splitting`,
   `extraspecial_z2Prod_cross_slice_singular`):**
   Because `2` is non-invertible at `p = 2`, Baer fails and produces Arf–Witt splitting.
   For EVERY `d ≥ 1` and EVERY `r : Nat`:
   - `α_4(Z_2^r × E_d^+) = 2^r · (2^{2d} + 2^d)`
   - `α_4(Z_2^r × E_d^-) = 2^r · (2^{2d} + 2^{d-1})`
   - Exact splitting: `α_4(Z_2^r × E_d^+) - α_4(Z_2^r × E_d^-) = 2^{r + d - 1}`
   - **Cross-Slice Global Isotropic Rigidity**: in ANY 4-AP-free subset of `Z_2 × E_d^±`,
     even doubled cosets in OPPOSITE `Z_2`-slices must be mutually singular (`Q^±(u ⊕ w) = 0`)!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BaerNilpotentAndArfProduct

open Order64Abelian
open Extraspecial3APEscape
open Extraspecial3APEscape.FinGroup3
open ExtraspecialExactArfWitt

/-! ## Section 1. Universal All-`k` Baer Hypergraph Isomorphism for Class-2 Nilpotent Groups -/

/-- General `k`-term right arithmetic progression step `a * g^m` in any `FinGroup n`. -/
def iterMul {n : Nat} (G : FinGroup n) (a g : Fin n) : Nat → Fin n
  | 0 => a
  | m + 1 => G.mul (iterMul G a g m) g

/-- General `k`-distinct-term right arithmetic progression in `G` inside `S : Fin n → Bool`. -/
def HasKAP (k : Nat) {n : Nat} (G : FinGroup n) (S : Fin n → Bool) : Prop :=
  ∃ a g : Fin n,
    (∀ i, i < k → S (iterMul G a g i) = true) ∧
    (∀ i j, i < j → j < k → iterMul G a g i ≠ iterMul G a g j)

def APKFree (k : Nat) {n : Nat} (G : FinGroup n) (S : Fin n → Bool) : Prop :=
  ¬ HasKAP k G S

/-- Group power `x^m` in any `FinGroup n`. -/
def gpow {n : Nat} (G : FinGroup n) (x : Fin n) : Nat → Fin n
  | 0 => G.one
  | m + 1 => G.mul (gpow G x m) x

/-- Commutator `[x, y] = x⁻¹ y⁻¹ x y`. -/
def gcomm {n : Nat} (G : FinGroup n) (x y : Fin n) : Fin n :=
  G.mul (G.mul (G.inv x) (G.inv y)) (G.mul x y)

/-- `z` lies in the center `Z(G)`. -/
def IsCentral {n : Nat} (G : FinGroup n) (z : Fin n) : Prop :=
  ∀ x : Fin n, G.mul z x = G.mul x z

/-- `G` has nilpotency class `≤ 2`: every commutator is central. -/
def IsClass2 {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, IsCentral G (gcomm G x y)

/-- A central halving map `half : Fin n → Fin n` on the center `Z(G)`. -/
structure HasCentralHalving {n : Nat} (G : FinGroup n) (half : Fin n → Fin n) : Prop where
  central : ∀ z, IsCentral G z → IsCentral G (half z)
  sq : ∀ z, IsCentral G z → G.mul (half z) (half z) = z
  mul_hom : ∀ z w, IsCentral G z → IsCentral G w →
    half (G.mul z w) = G.mul (half z) (half w)
  one_eq : half G.one = G.one

/-! ### Elementary Group & Class-2 Commutator Identities -/

private theorem mul_right_cancel {n : Nat} (G : FinGroup n) {a b c : Fin n}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem inv_one_eq {n : Nat} (G : FinGroup n) : G.inv G.one = G.one := by
  apply G.mul_left_cancel (a := G.one)
  rw [G.mul_inv, G.mul_one]

private theorem inv_inv_eq {n : Nat} (G : FinGroup n) (x : Fin n) : G.inv (G.inv x) = x := by
  apply G.mul_left_cancel (a := G.inv x)
  rw [G.mul_inv, G.inv_mul]

private theorem inv_mul_eq {n : Nat} (G : FinGroup n) (x y : Fin n) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  apply G.mul_left_cancel (a := G.mul x y)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc y (G.inv y) (G.inv x), G.mul_inv, G.one_mul, G.mul_inv]

private theorem central_one {n : Nat} (G : FinGroup n) : IsCentral G G.one := fun x => by
  rw [G.one_mul, G.mul_one]

private theorem central_mul {n : Nat} (G : FinGroup n) {z w : Fin n}
    (hz : IsCentral G z) (hw : IsCentral G w) : IsCentral G (G.mul z w) := fun x => by
  rw [G.mul_assoc, hw x, ← G.mul_assoc, hz x, G.mul_assoc]

private theorem central_inv {n : Nat} (G : FinGroup n) {z : Fin n}
    (hz : IsCentral G z) : IsCentral G (G.inv z) := fun x => by
  apply G.mul_left_cancel (a := z)
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  rw [← G.mul_assoc, hz x, G.mul_assoc, G.mul_inv, G.mul_one]

private theorem gpow_add {n : Nat} (G : FinGroup n) (x : Fin n) (a b : Nat) :
    gpow G x (a + b) = G.mul (gpow G x a) (gpow G x b) := by
  induction b with
  | zero => simp only [Nat.add_zero, gpow, G.mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [gpow]
    rw [ih, G.mul_assoc]

private theorem gpow_central {n : Nat} (G : FinGroup n) {z : Fin n} (hz : IsCentral G z) (m : Nat) :
    IsCentral G (gpow G z m) := by
  induction m with
  | zero => exact central_one G
  | succ k ih => exact central_mul G ih hz

private theorem gpow_mul_comm {n : Nat} (G : FinGroup n) {z w : Fin n}
    (hzw : G.mul z w = G.mul w z) (m : Nat) :
    gpow G (G.mul z w) m = G.mul (gpow G z m) (gpow G w m) := by
  induction m with
  | zero => simp only [gpow, G.one_mul]
  | succ k ih =>
    simp only [gpow]
    rw [ih]
    have hw_pow : ∀ r : Nat, G.mul (gpow G w r) z = G.mul z (gpow G w r) := by
      intro r
      induction r with
      | zero => simp only [gpow, G.one_mul, G.mul_one]
      | succ j ihj =>
        simp only [gpow]
        rw [G.mul_assoc, ← hzw, ← G.mul_assoc, ihj, G.mul_assoc]
    rw [G.mul_assoc, ← G.mul_assoc (gpow G w k) z w, hw_pow k, G.mul_assoc, ← G.mul_assoc]

private theorem gpow_one {n : Nat} (G : FinGroup n) (m : Nat) : gpow G G.one m = G.one := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [gpow, ih, G.one_mul]

/-- **Odd Central Exponent Halving:** if every central element satisfies `z^{2m+1} = 1`,
    then `z ↦ z^{m+1}` is a genuine central halving map (`HasCentralHalving`). -/
theorem odd_central_exponent_halving {n : Nat} (G : FinGroup n) (m : Nat)
    (hexp : ∀ z, IsCentral G z → gpow G z (2 * m + 1) = G.one) :
    HasCentralHalving G (fun z => gpow G z (m + 1)) where
  central z hz := gpow_central G hz (m + 1)
  sq z hz := by
    rw [← gpow_add G z (m + 1) (m + 1)]
    have hidx : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hidx, gpow, hexp z hz, G.one_mul]
  mul_hom z w hz _ := gpow_mul_comm G (hz w) (m + 1)
  one_eq := gpow_one G (m + 1)

private theorem swap_mul_comm {n : Nat} (G : FinGroup n) (x y : Fin n) :
    G.mul (G.mul y x) (gcomm G x y) = G.mul x y := by
  unfold gcomm
  rw [← G.mul_assoc, G.mul_assoc y x (G.mul (G.inv x) (G.inv y)),
      ← G.mul_assoc x (G.inv x) (G.inv y), G.mul_inv, G.one_mul, G.mul_inv, G.one_mul]

private theorem gcomm_self {n : Nat} (G : FinGroup n) (x : Fin n) : gcomm G x x = G.one := by
  unfold gcomm
  rw [G.mul_assoc (G.inv x) (G.inv x) (G.mul x x),
      ← G.mul_assoc (G.inv x) x x, G.inv_mul, G.one_mul, G.inv_mul]

private theorem gcomm_one_left {n : Nat} (G : FinGroup n) (x : Fin n) : gcomm G G.one x = G.one := by
  unfold gcomm
  rw [inv_one_eq, G.one_mul, G.one_mul, G.inv_mul]

private theorem gcomm_one_right {n : Nat} (G : FinGroup n) (x : Fin n) : gcomm G x G.one = G.one := by
  unfold gcomm
  rw [inv_one_eq, G.mul_one, G.mul_one, G.inv_mul]

private theorem gcomm_inv {n : Nat} (G : FinGroup n) (x y : Fin n) :
    G.inv (gcomm G x y) = gcomm G y x := by
  unfold gcomm
  rw [inv_mul_eq, inv_mul_eq, inv_mul_eq, inv_inv_eq, inv_inv_eq]

private theorem gcomm_mul_inv_self {n : Nat} (G : FinGroup n) (x y : Fin n) :
    G.mul (gcomm G x y) (gcomm G y x) = G.one := by
  rw [← gcomm_inv G x y, G.mul_inv]

private theorem gcomm_central_left {n : Nat} (G : FinGroup n) {z : Fin n} (hz : IsCentral G z) (x : Fin n) :
    gcomm G z x = G.one := by
  apply G.mul_left_cancel (a := G.mul x z)
  rw [swap_mul_comm, G.mul_one, hz x]

private theorem gcomm_central_right {n : Nat} (G : FinGroup n) {z : Fin n} (hz : IsCentral G z) (x : Fin n) :
    gcomm G x z = G.one := by
  rw [← gcomm_inv, gcomm_central_left G hz x, inv_one_eq]

private theorem gcomm_mul_left {n : Nat} (G : FinGroup n) (hc2 : IsClass2 G) (x y w : Fin n) :
    gcomm G (G.mul x y) w = G.mul (gcomm G x w) (gcomm G y w) := by
  apply G.mul_left_cancel (a := G.mul w (G.mul x y))
  rw [swap_mul_comm]
  have hx := swap_mul_comm G x w
  have hy := swap_mul_comm G y w
  have hcx := hc2 x w
  calc G.mul (G.mul x y) w
      = G.mul x (G.mul y w) := G.mul_assoc x y w
    _ = G.mul x (G.mul (G.mul w y) (gcomm G y w)) := by rw [hy]
    _ = G.mul (G.mul (G.mul x w) y) (gcomm G y w) := by rw [← G.mul_assoc, ← G.mul_assoc]
    _ = G.mul (G.mul (G.mul (G.mul (G.mul w x) (gcomm G x w)) y) (gcomm G y w)) G.one := by
          rw [hx, G.mul_one]
    _ = G.mul (G.mul (G.mul w x) (G.mul (gcomm G x w) y)) (gcomm G y w) := by
          rw [G.mul_one, G.mul_assoc (G.mul w x) (gcomm G x w) y]
    _ = G.mul (G.mul (G.mul w x) (G.mul y (gcomm G x w))) (gcomm G y w) := by
          rw [hcx y]
    _ = G.mul (G.mul w (G.mul x y)) (G.mul (gcomm G x w) (gcomm G y w)) := by
          rw [← G.mul_assoc (G.mul w x) y (gcomm G x w), G.mul_assoc w x y,
              G.mul_assoc (G.mul w (G.mul x y)) (gcomm G x w) (gcomm G y w)]

private theorem gcomm_mul_right {n : Nat} (G : FinGroup n) (hc2 : IsClass2 G) (w x y : Fin n) :
    gcomm G w (G.mul x y) = G.mul (gcomm G w x) (gcomm G w y) := by
  have h1 := gcomm_mul_left G hc2 x y w
  have h2 := congrArg G.inv h1
  rw [gcomm_inv, inv_mul_eq, gcomm_inv, gcomm_inv] at h2
  rw [h2, (hc2 w y) (gcomm G w x)]

private theorem gcomm_inv_right {n : Nat} (G : FinGroup n) (hc2 : IsClass2 G) (x y : Fin n) :
    gcomm G x (G.inv y) = gcomm G y x := by
  apply G.mul_left_cancel (a := gcomm G x y)
  rw [← gcomm_mul_right G hc2 x y (G.inv y), G.mul_inv, gcomm_one_right, gcomm_mul_inv_self]

/-- **Baer Circle Operation:** `x ⊕ y := x · y · [y, x]^{1/2}`. -/
def baerMul {n : Nat} (G : FinGroup n) (half : Fin n → Fin n) (x y : Fin n) : Fin n :=
  G.mul (G.mul x y) (half (gcomm G y x))

/-- **Baer Abelian Group:** for any class-2 nilpotent `G` with central halving `half`,
    `(Fin n, baerMul G half, G.one, G.inv)` is a genuine finite **abelian** group. -/
def baerGroup {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) : FinGroup n where
  mul := baerMul G half
  one := G.one
  inv := G.inv
  mul_assoc a b c := by
    unfold baerMul
    have hba := hh.central _ (hc2 b a)
    have hcb := hh.central _ (hc2 c b)
    have hcommL : gcomm G c (G.mul (G.mul a b) (half (gcomm G b a))) =
                  G.mul (gcomm G c a) (gcomm G c b) := by
      rw [gcomm_mul_right G hc2, gcomm_central_right G hba c, G.mul_one, gcomm_mul_right G hc2]
    have hcommR : gcomm G (G.mul (G.mul b c) (half (gcomm G c b))) a =
                  G.mul (gcomm G b a) (gcomm G c a) := by
      rw [gcomm_mul_left G hc2, gcomm_central_left G hcb a, G.mul_one, gcomm_mul_left G hc2]
    rw [hcommL, hcommR]
    rw [hh.mul_hom _ _ (hc2 c a) (hc2 c b), hh.mul_hom _ _ (hc2 b a) (hc2 c a)]
    -- Move all central half-commutators to the right and sort them
    have h1 : G.mul (G.mul (G.mul (G.mul a b) (half (gcomm G b a))) c)
                    (G.mul (half (gcomm G c a)) (half (gcomm G c b))) =
              G.mul (G.mul (G.mul a b) c)
                    (G.mul (half (gcomm G b a)) (G.mul (half (gcomm G c a)) (half (gcomm G c b)))) := by
      rw [G.mul_assoc (G.mul a b) (half (gcomm G b a)) c, hba c,
          ← G.mul_assoc (G.mul a b) c (half (gcomm G b a)),
          G.mul_assoc (G.mul (G.mul a b) c)]
    have h2 : G.mul (G.mul a (G.mul (G.mul b c) (half (gcomm G c b))))
                    (G.mul (half (gcomm G b a)) (half (gcomm G c a))) =
              G.mul (G.mul (G.mul a b) c)
                    (G.mul (half (gcomm G c b)) (G.mul (half (gcomm G b a)) (half (gcomm G c a)))) := by
      rw [← G.mul_assoc a (G.mul b c) (half (gcomm G c b)), ← G.mul_assoc a b c,
          G.mul_assoc (G.mul (G.mul a b) c)]
    rw [h1, h2]
    congr 1
    have hca := hh.central _ (hc2 c a)
    rw [hcb (G.mul (half (gcomm G b a)) (half (gcomm G c a))), G.mul_assoc]
  one_mul a := by
    unfold baerMul
    rw [G.one_mul, gcomm_one_right, hh.one_eq, G.mul_one]
  mul_one a := by
    unfold baerMul
    rw [G.mul_one, gcomm_one_left, hh.one_eq, G.mul_one]
  inv_mul a := by
    unfold baerMul
    rw [G.inv_mul, G.one_mul, gcomm_inv_right G hc2, gcomm_self, hh.one_eq]
  mul_inv a := by
    unfold baerMul
    rw [G.mul_inv, G.one_mul, ← gcomm_inv, gcomm_inv_right G hc2, gcomm_self, inv_one_eq, hh.one_eq]

/-- **Baer Group Commutativity:** `(G, ⊕)` is abelian! -/
theorem baerGroup_comm {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) (x y : Fin n) :
    (baerGroup G half hc2 hh).mul x y = (baerGroup G half hc2 hh).mul y x := by
  change baerMul G half x y = baerMul G half y x
  unfold baerMul
  have hswap : G.mul y x = G.mul (G.mul x y) (gcomm G y x) := (swap_mul_comm G y x).symm
  have hsq := hh.sq _ (hc2 y x)
  have hcancel : G.mul (gcomm G y x) (half (gcomm G x y)) = half (gcomm G y x) := by
    calc G.mul (gcomm G y x) (half (gcomm G x y))
        = G.mul (G.mul (half (gcomm G y x)) (half (gcomm G y x))) (half (gcomm G x y)) := by rw [hsq]
      _ = G.mul (half (gcomm G y x)) (G.mul (half (gcomm G y x)) (half (gcomm G x y))) := G.mul_assoc _ _ _
      _ = G.mul (half (gcomm G y x)) (half (G.mul (gcomm G y x) (gcomm G x y))) := by
            rw [← hh.mul_hom _ _ (hc2 y x) (hc2 x y)]
      _ = half (gcomm G y x) := by rw [gcomm_mul_inv_self, hh.one_eq, G.mul_one]
  calc G.mul (G.mul x y) (half (gcomm G y x))
      = G.mul (G.mul x y) (G.mul (gcomm G y x) (half (gcomm G x y))) := by rw [hcancel]
    _ = G.mul (G.mul (G.mul x y) (gcomm G y x)) (half (gcomm G x y)) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul y x) (half (gcomm G x y)) := by rw [← hswap]

/-- Key commutator invariance along any progression `a * g^m`: `[g, a * g^m] = [g, a]`. -/
private theorem gcomm_iterMul_right {n : Nat} (G : FinGroup n) (hc2 : IsClass2 G)
    (a g : Fin n) (m : Nat) :
    gcomm G g (iterMul G a g m) = gcomm G g a := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [iterMul]
    rw [gcomm_mul_right G hc2, gcomm_self, G.mul_one, ih]

/-- **Core Baer Progression Identity:**
    For EVERY `a, g ∈ G` and EVERY `m : Nat`, setting the Baer step `d := g · [a, g]^{1/2}` gives:
    `iterMul (baerGroup G half) a d m = iterMul G a g m`! -/
theorem baer_iterMul_eq {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) (a g : Fin n) (m : Nat) :
    iterMul (baerGroup G half hc2 hh) a (G.mul g (half (gcomm G a g))) m = iterMul G a g m := by
  let d := G.mul g (half (gcomm G a g))
  have hcent : IsCentral G (half (gcomm G a g)) := hh.central _ (hc2 a g)
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [iterMul]
    rw [ih]
    change baerMul G half (iterMul G a g k) d = G.mul (iterMul G a g k) g
    unfold baerMul
    have hcomm_d : gcomm G d (iterMul G a g k) = gcomm G g a := by
      dsimp only [d]
      rw [gcomm_mul_left G hc2, gcomm_central_left G hcent, G.mul_one, gcomm_iterMul_right G hc2]
    rw [hcomm_d]
    dsimp only [d]
    rw [← G.mul_assoc (iterMul G a g k) g (half (gcomm G a g)),
        G.mul_assoc (G.mul (iterMul G a g k) g) (half (gcomm G a g)) (half (gcomm G g a)),
        ← hh.mul_hom _ _ (hc2 a g) (hc2 g a),
        gcomm_mul_inv_self, hh.one_eq, G.mul_one]

/-- **Converse Baer Progression Identity:**
    For EVERY `a, d ∈ G`, setting `g := d · [d, a]^{1/2}` recovers `iterMul G a g m = iterMul (baerGroup) a d m`. -/
theorem baer_iterMul_inv_eq {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) (a d : Fin n) (m : Nat) :
    iterMul G a (G.mul d (half (gcomm G d a))) m = iterMul (baerGroup G half hc2 hh) a d m := by
  let g := G.mul d (half (gcomm G d a))
  have hcent : IsCentral G (half (gcomm G d a)) := hh.central _ (hc2 d a)
  have hstep : G.mul g (half (gcomm G a g)) = d := by
    have hc : gcomm G a g = gcomm G a d := by
      dsimp only [g]
      rw [gcomm_mul_right G hc2, gcomm_central_right G hcent, G.mul_one]
    rw [hc]
    dsimp only [g]
    rw [G.mul_assoc, ← hh.mul_hom _ _ (hc2 d a) (hc2 a d),
        gcomm_mul_inv_self, hh.one_eq, G.mul_one]
  have h := baer_iterMul_eq G half hc2 hh a g m
  rw [hstep] at h
  exact h.symm

/-- **MAIN THEOREM 1 — Universal All-`k` Baer Hypergraph Isomorphism:**
    For EVERY finite class-2 nilpotent group `G` with central halving `half`, EVERY `k : Nat`,
    and EVERY subset `S : Fin n → Bool`, `S` contains a `k`-AP in `(G, ·)` IF AND ONLY IF
    `S` contains a `k`-AP in the Baer abelian group `(G, ⊕)`. -/
theorem baer_hasKAP_iff_all_k {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) (k : Nat) (S : Fin n → Bool) :
    HasKAP k G S ↔ HasKAP k (baerGroup G half hc2 hh) S := by
  constructor
  · rintro ⟨a, g, hmem, hdist⟩
    refine ⟨a, G.mul g (half (gcomm G a g)), ?_, ?_⟩
    · intro i hi; rw [baer_iterMul_eq]; exact hmem i hi
    · intro i j hij hj; rw [baer_iterMul_eq, baer_iterMul_eq]; exact hdist i j hij hj
  · rintro ⟨a, d, hmem, hdist⟩
    refine ⟨a, G.mul d (half (gcomm G d a)), ?_, ?_⟩
    · intro i hi; rw [baer_iterMul_inv_eq]; exact hmem i hi
    · intro i j hij hj; rw [baer_iterMul_inv_eq, baer_iterMul_inv_eq]; exact hdist i j hij hj

/-- Exact transfer of `AP3Free` and `ExactMax3` to the Baer abelian group. -/
theorem baer_ap3_iff {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) (S : Fin n → Bool) :
    AP3Free G S ↔ AP3Free (baerGroup G half hc2 hh) S := by
  have hhas : Has3AP G S ↔ Has3AP (baerGroup G half hc2 hh) S := by
    constructor
    · rintro ⟨a, g, m0, m1, m2, d01, d02, d12⟩
      have h1 := baer_iterMul_eq G half hc2 hh a g 1
      have h2 := baer_iterMul_eq G half hc2 hh a g 2
      simp only [iterMul] at h1 h2
      refine ⟨a, G.mul g (half (gcomm G a g)), m0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact m1
      · rw [h2]; exact m2
      · rw [h1]; exact d01
      · rw [h2]; exact d02
      · rw [h2, h1]; exact d12
    · rintro ⟨a, d, m0, m1, m2, d01, d02, d12⟩
      have h1 := baer_iterMul_inv_eq G half hc2 hh a d 1
      have h2 := baer_iterMul_inv_eq G half hc2 hh a d 2
      simp only [iterMul] at h1 h2
      refine ⟨a, G.mul d (half (gcomm G d a)), m0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact m1
      · rw [h2]; exact m2
      · rw [h1]; exact d01
      · rw [h2]; exact d02
      · rw [h2, h1]; exact d12
  exact not_congr hhas

theorem baer_exactMax3_iff {n M : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) :
    ExactMax3 G M ↔ ExactMax3 (baerGroup G half hc2 hh) M := by
  constructor
  · rintro ⟨⟨S, hS, hc⟩, hU⟩
    exact ⟨⟨S, (baer_ap3_iff G half hc2 hh S).mp hS, hc⟩,
           fun T hT => hU T ((baer_ap3_iff G half hc2 hh T).mpr hT)⟩
  · rintro ⟨⟨S, hS, hc⟩, hU⟩
    exact ⟨⟨S, (baer_ap3_iff G half hc2 hh S).mpr hS, hc⟩,
           fun T hT => hU T ((baer_ap3_iff G half hc2 hh T).mp hT)⟩

/-- Exact transfer of `AP4Free` and `ExactMax` to the Baer abelian group. -/
theorem baer_ap4_iff {n : Nat} (G : FinGroup n) (half : Fin n → Fin n)
    (hc2 : IsClass2 G) (hh : HasCentralHalving G half) (S : Fin n → Bool) :
    G.AP4Free S ↔ (baerGroup G half hc2 hh).AP4Free S := by
  have hhas : G.Has4AP S ↔ (baerGroup G half hc2 hh).Has4AP S := by
    constructor
    · rintro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
      have h1 := baer_iterMul_eq G half hc2 hh a g 1
      have h2 := baer_iterMul_eq G half hc2 hh a g 2
      have h3 := baer_iterMul_eq G half hc2 hh a g 3
      simp only [iterMul] at h1 h2 h3
      refine ⟨a, G.mul g (half (gcomm G a g)), m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact m1
      · rw [h2]; exact m2
      · rw [h3]; exact m3
      · rw [h1]; exact d01
      · rw [h2]; exact d02
      · rw [h3]; exact d03
      · rw [h2, h1]; exact d12
      · rw [h3, h1]; exact d13
      · rw [h3, h2]; exact d23
    · rintro ⟨a, d, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
      have h1 := baer_iterMul_inv_eq G half hc2 hh a d 1
      have h2 := baer_iterMul_inv_eq G half hc2 hh a d 2
      have h3 := baer_iterMul_inv_eq G half hc2 hh a d 3
      simp only [iterMul] at h1 h2 h3
      refine ⟨a, G.mul d (half (gcomm G d a)), m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact m1
      · rw [h2]; exact m2
      · rw [h3]; exact m3
      · rw [h1]; exact d01
      · rw [h2]; exact d02
      · rw [h3]; exact d03
      · rw [h2, h1]; exact d12
      · rw [h3, h1]; exact d13
      · rw [h3, h2]; exact d23
  exact not_congr hhas

/-! ### Group Isomorphism Transfer of `HasKAP` & `ExactMax3` -/

/-- Explicit bijection + homomorphism between two `FinGroup n` instances. -/
structure FinGroupIso {n : Nat} (G H : FinGroup n) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

private theorem iso_iterMul {n : Nat} {G H : FinGroup n} (φ : FinGroupIso G H)
    (a g : Fin n) (m : Nat) :
    φ.toFun (iterMul G a g m) = iterMul H (φ.toFun a) (φ.toFun g) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [iterMul]
    rw [φ.map_mul, ih]

private theorem iso_inv_map_mul {n : Nat} {G H : FinGroup n} (φ : FinGroupIso G H)
    (x y : Fin n) : φ.invFun (H.mul x y) = G.mul (φ.invFun x) (φ.invFun y) := by
  have h : φ.toFun (φ.invFun (H.mul x y)) = φ.toFun (G.mul (φ.invFun x) (φ.invFun y)) := by
    rw [φ.right_inv, φ.map_mul, φ.right_inv, φ.right_inv]
  have h2 := congrArg φ.invFun h
  rwa [φ.left_inv, φ.left_inv] at h2

theorem iso_hasKAP_iff {n : Nat} {G H : FinGroup n} (φ : FinGroupIso G H)
    (k : Nat) (S : Fin n → Bool) :
    HasKAP k G S ↔ HasKAP k H (fun y => S (φ.invFun y)) := by
  constructor
  · rintro ⟨a, g, hmem, hdist⟩
    refine ⟨φ.toFun a, φ.toFun g, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [← iso_iterMul φ a g i, φ.left_inv]
      exact hmem i hi
    · intro i j hij hj heq
      rw [← iso_iterMul φ a g i, ← iso_iterMul φ a g j] at heq
      have h2 := congrArg φ.invFun heq
      rw [φ.left_inv, φ.left_inv] at h2
      exact hdist i j hij hj h2
  · rintro ⟨a, g, hmem, hdist⟩
    let ψ : FinGroupIso H G :=
      ⟨φ.invFun, φ.toFun, φ.right_inv, φ.left_inv, iso_inv_map_mul φ⟩
    refine ⟨φ.invFun a, φ.invFun g, ?_, ?_⟩
    · intro i hi
      have h := iso_iterMul ψ a g i
      dsimp only [ψ] at h
      rw [← h]
      exact hmem i hi
    · intro i j hij hj heq
      have h1 := iso_iterMul ψ a g i
      have h2 := iso_iterMul ψ a g j
      dsimp only [ψ] at h1 h2
      rw [← h1, ← h2] at heq
      have h3 := congrArg φ.toFun heq
      rw [φ.right_inv, φ.right_inv] at h3
      exact hdist i j hij hj h3

/-! ## Section 2. Infinite Family of Odd-Modulus Extraspecial Heisenberg Groups `p_+^{1+2d}` -/

/-- Base-`p` digit `i` of natural number `u`. -/
def basePDigit (p u i : Nat) : Nat := (u / p ^ i) % p

/-- Reconstruct a base-`p` vector of length `k` from a coordinate function `f : Nat → Nat`. -/
def fromBaseP (p : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f 0 % p + p * fromBaseP p k (fun i => f (i + 1))

private theorem fromBaseP_lt (p : Nat) (hp : 1 ≤ p) :
    ∀ (k : Nat) (f : Nat → Nat), fromBaseP p k f < p ^ k
  | 0, _ => by simp [fromBaseP]
  | k + 1, f => by
    simp only [fromBaseP]
    have h0 : f 0 % p < p := Nat.mod_lt _ (by omega)
    have hih := fromBaseP_lt p hp k (fun i => f (i + 1))
    have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : p * (fromBaseP p k (fun i => f (i + 1)) + 1) ≤ p * p ^ k :=
      Nat.mul_le_mul_left p hih
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem basePDigit_fromBaseP (p : Nat) (hp : 1 ≤ p) :
    ∀ (k : Nat) (f : Nat → Nat) (i : Nat), i < k →
      basePDigit p (fromBaseP p k f) i = f i % p
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, f, 0, _ => by
    simp only [basePDigit, Nat.pow_zero, Nat.div_one, fromBaseP]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  | k + 1, f, i + 1, hi => by
    simp only [basePDigit, fromBaseP]
    have hpow : p ^ (i + 1) = p * p ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have h0 : f 0 % p < p := Nat.mod_lt _ (by omega)
    have hdiv : (f 0 % p + p * fromBaseP p k (fun j => f (j + 1))) / p =
                fromBaseP p k (fun j => f (j + 1)) := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [hdiv]
    exact basePDigit_fromBaseP p hp k (fun j => f (j + 1)) i (by omega)

private theorem fromBaseP_basePDigit (p : Nat) (hp : 1 ≤ p) :
    ∀ (k u : Nat), u < p ^ k → fromBaseP p k (basePDigit p u) = u
  | 0, u, hu => by simp only [Nat.pow_zero] at hu; simp only [fromBaseP]; omega
  | k + 1, u, hu => by
    simp only [fromBaseP]
    have h0 : basePDigit p u 0 % p = u % p := by
      simp only [basePDigit, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
    have hshift : (fun i => basePDigit p u (i + 1)) = basePDigit p (u / p) := by
      funext i
      simp only [basePDigit]
      have hpow : p ^ (i + 1) = p * p ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
    have hu_div : u / p < p ^ k := by
      have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hu
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by rw [Nat.mul_comm]; exact hu)
    rw [h0, hshift, fromBaseP_basePDigit p hp k (u / p) hu_div]
    have hdm := Nat.div_add_mod u p
    omega

private theorem fromBaseP_congr (p k : Nat) {f g : Nat → Nat}
    (h : ∀ i, i < k → f i % p = g i % p) : fromBaseP p k f = fromBaseP p k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [fromBaseP]
    rw [h 0 (Nat.zero_lt_succ m)]
    congr 1; congr 1
    exact ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-- Coordinate-wise dot product `∑_{i=0}^{d-1} x_i y_i` (mod `p`) on base-`p` digits:
    `x` occupies digits `0..d-1`, `y` occupies digits `d..2d-1`, `z` occupies digit `2d`. -/
def dotMod (p d u v : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => (go k + basePDigit p u k * basePDigit p v (d + k)) % p
  go d

private theorem fromBaseP_zero (p : Nat) : ∀ m : Nat, fromBaseP p m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp only [fromBaseP, Nat.zero_mod, Nat.zero_add, fromBaseP_zero p m, Nat.mul_zero]

private theorem mod_add_left_mod (p a b : Nat) : (a % p + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_right_mod (p a b : Nat) : (a + b % p) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_sub_cancel (p a : Nat) (hp : 1 ≤ p) :
    (a + (p - a % p)) % p = 0 := by
  rw [Nat.add_mod]
  have ha : a % p < p := Nat.mod_lt _ (by omega)
  have h1 : (p - a % p) % p = if a % p = 0 then 0 else p - a % p := by
    if h0 : a % p = 0 then simp [h0, Nat.mod_self]
    else simp [h0, Nat.mod_eq_of_lt (by omega : p - a % p < p)]
  rw [h1]
  split
  · next h0 => rw [h0, Nat.add_zero, Nat.zero_mod]
  · next h0 =>
    have : a % p + (p - a % p) = p := by omega
    rw [this, Nat.mod_self]

private theorem dotMod_congr_left (p d u1 u2 v : Nat)
    (h : ∀ i, i < d → basePDigit p u1 i = basePDigit p u2 i) :
    dotMod p d u1 v = dotMod p d u2 v := by
  unfold dotMod
  suffices ∀ k, k ≤ d → dotMod.go p d u1 v k = dotMod.go p d u2 v k from this d (Nat.le_refl d)
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [dotMod.go]
    rw [ih (by omega), h m (by omega)]

private theorem dotMod_congr_right (p d u v1 v2 : Nat)
    (h : ∀ i, i < d → basePDigit p v1 (d + i) = basePDigit p v2 (d + i)) :
    dotMod p d u v1 = dotMod p d u v2 := by
  unfold dotMod
  suffices ∀ k, k ≤ d → dotMod.go p d u v1 k = dotMod.go p d u v2 k from this d (Nat.le_refl d)
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [dotMod.go]
    rw [ih (by omega), h m (by omega)]

private theorem dotMod_zero_left (p d v : Nat) : dotMod p d 0 v = 0 := by
  unfold dotMod
  suffices ∀ k, dotMod.go p d 0 v k = 0 from this d
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [dotMod.go, ih, basePDigit, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

private theorem dotMod_zero_right (p d u : Nat) : dotMod p d u 0 = 0 := by
  unfold dotMod
  suffices ∀ k, dotMod.go p d u 0 k = 0 from this d
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [dotMod.go, ih, basePDigit, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]

private theorem dotMod_add_left (p d u1 u2 w v : Nat)
    (h : ∀ i, i < d → basePDigit p w i = (basePDigit p u1 i + basePDigit p u2 i) % p) :
    dotMod p d w v % p = (dotMod p d u1 v + dotMod p d u2 v) % p := by
  unfold dotMod
  suffices ∀ k, k ≤ d →
      dotMod.go p d w v k % p = (dotMod.go p d u1 v k + dotMod.go p d u2 v k) % p from
    this d (Nat.le_refl d)
  intro k hk
  induction k with
  | zero => simp [dotMod.go]
  | succ m ih =>
    simp only [dotMod.go, Nat.mod_mod]
    have ihm := ih (by omega)
    rw [h m (by omega)]
    rw [Nat.add_mod (dotMod.go p d w v m), ihm]
    have hm1 : (basePDigit p u1 m + basePDigit p u2 m) % p * basePDigit p v (d + m) % p =
               (basePDigit p u1 m * basePDigit p v (d + m) + basePDigit p u2 m * basePDigit p v (d + m)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
    rw [hm1, ← Nat.add_mod, mod_add_left_mod, mod_add_right_mod]
    congr 1; omega

private theorem dotMod_add_right (p d u v1 v2 w : Nat)
    (h : ∀ i, i < d → basePDigit p w (d + i) = (basePDigit p v1 (d + i) + basePDigit p v2 (d + i)) % p) :
    dotMod p d u w % p = (dotMod p d u v1 + dotMod p d u v2) % p := by
  unfold dotMod
  suffices ∀ k, k ≤ d →
      dotMod.go p d u w k % p = (dotMod.go p d u v1 k + dotMod.go p d u v2 k) % p from
    this d (Nat.le_refl d)
  intro k hk
  induction k with
  | zero => simp [dotMod.go]
  | succ m ih =>
    simp only [dotMod.go, Nat.mod_mod]
    have ihm := ih (by omega)
    rw [h m (by omega)]
    rw [Nat.add_mod (dotMod.go p d u w m), ihm]
    have hm1 : basePDigit p u m * ((basePDigit p v1 (d + m) + basePDigit p v2 (d + m)) % p) % p =
               (basePDigit p u m * basePDigit p v1 (d + m) + basePDigit p u m * basePDigit p v2 (d + m)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
    rw [hm1, ← Nat.add_mod, mod_add_left_mod, mod_add_right_mod]
    congr 1; omega

private theorem dotMod_neg_self (p d u w : Nat) (hp : 1 ≤ p)
    (hx : ∀ i, i < d → basePDigit p w i = (p - basePDigit p u i) % p)
    (hy : ∀ i, i < d → basePDigit p w (d + i) = (p - basePDigit p u (d + i)) % p) :
    dotMod p d w u % p = (p - dotMod p d u u % p) % p ∧
    dotMod p d u w % p = (p - dotMod p d u u % p) % p := by
  have hsumL : (dotMod p d u u + dotMod p d w u) % p = 0 := by
    have h0 : dotMod p d 0 u % p = (dotMod p d u u + dotMod p d w u) % p := by
      apply dotMod_add_left p d u w 0 u
      intro i hi
      rw [hx i hi, mod_add_right_mod]
      have hd_lt : basePDigit p u i < p := Nat.mod_lt _ (by omega)
      have hsum : basePDigit p u i + (p - basePDigit p u i) = p := by omega
      rw [hsum, Nat.mod_self]
      simp [basePDigit]
    rw [← h0, dotMod_zero_left, Nat.zero_mod]
  have hsumR : (dotMod p d u u + dotMod p d u w) % p = 0 := by
    have h0 : dotMod p d u 0 % p = (dotMod p d u u + dotMod p d u w) % p := by
      apply dotMod_add_right p d u u w 0
      intro i hi
      rw [hy i hi, mod_add_right_mod]
      have hd_lt : basePDigit p u (d + i) < p := Nat.mod_lt _ (by omega)
      have hsum : basePDigit p u (d + i) + (p - basePDigit p u (d + i)) = p := by omega
      rw [hsum, Nat.mod_self]
      simp [basePDigit]
    rw [← h0, dotMod_zero_right, Nat.zero_mod]
  have hneg_uniq : ∀ a b : Nat, (a + b) % p = 0 → b % p = (p - a % p) % p := by
    intro a b hab
    have ha : a % p < p := Nat.mod_lt _ (by omega)
    have hb : b % p < p := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod] at hab
    if ha0 : a % p = 0 then
      rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt hb] at hab
      rw [ha0, Nat.sub_zero, Nat.mod_self, hab]
    else
      have hge : p ≤ a % p + b % p := by
        if hltp : a % p + b % p < p then
          rw [Nat.mod_eq_of_lt hltp] at hab; omega
        else omega
      have hsub : (a % p + b % p) % p = a % p + b % p - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hab
      rw [Nat.mod_eq_of_lt (by omega : p - a % p < p)]
      omega
  exact ⟨hneg_uniq _ _ hsumL, hneg_uniq _ _ hsumR⟩

/-- Elementary abelian group `(Z / pZ)^m` as a `FinGroup (p ^ m)`. -/
def vecModGroup (p m : Nat) (hp : 1 ≤ p) : FinGroup (p ^ m) where
  mul x y := ⟨fromBaseP p m (fun i => (basePDigit p x.val i + basePDigit p y.val i) % p),
              fromBaseP_lt p hp m _⟩
  one := ⟨0, Nat.pow_pos (by omega)⟩
  inv x := ⟨fromBaseP p m (fun i => (p - basePDigit p x.val i) % p),
            fromBaseP_lt p hp m _⟩
  mul_assoc a b c := by
    apply Fin.ext
    dsimp only
    apply fromBaseP_congr p m
    intro i hi
    rw [basePDigit_fromBaseP p hp m _ i hi, basePDigit_fromBaseP p hp m _ i hi]
    simp only [Nat.mod_mod]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (basePDigit p a.val i),
        Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    dsimp only
    have h1 : fromBaseP p m (fun i => (basePDigit p 0 i + basePDigit p a.val i) % p) =
              fromBaseP p m (basePDigit p a.val) := by
      apply fromBaseP_congr p m; intro i _
      simp only [basePDigit, Nat.zero_div, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    rw [h1, fromBaseP_basePDigit p hp m a.val a.isLt]
  mul_one a := by
    apply Fin.ext
    dsimp only
    have h1 : fromBaseP p m (fun i => (basePDigit p a.val i + basePDigit p 0 i) % p) =
              fromBaseP p m (basePDigit p a.val) := by
      apply fromBaseP_congr p m; intro i _
      simp only [basePDigit, Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    rw [h1, fromBaseP_basePDigit p hp m a.val a.isLt]
  inv_mul a := by
    apply Fin.ext
    dsimp only
    have h1 : fromBaseP p m (fun i =>
                (basePDigit p (fromBaseP p m (fun j => (p - basePDigit p a.val j) % p)) i +
                 basePDigit p a.val i) % p) =
              fromBaseP p m (fun _ => 0) := by
      apply fromBaseP_congr p m; intro i hi
      rw [basePDigit_fromBaseP p hp m _ i hi, Nat.mod_mod, Nat.mod_mod, mod_add_left_mod]
      have hd : basePDigit p a.val i < p := Nat.mod_lt _ (by omega)
      have : p - basePDigit p a.val i + basePDigit p a.val i = p := by omega
      rw [this, Nat.mod_self, Nat.zero_mod]
    rw [h1, fromBaseP_zero]
  mul_inv a := by
    apply Fin.ext
    dsimp only
    have h1 : fromBaseP p m (fun i =>
                (basePDigit p a.val i +
                 basePDigit p (fromBaseP p m (fun j => (p - basePDigit p a.val j) % p)) i) % p) =
              fromBaseP p m (fun _ => 0) := by
      apply fromBaseP_congr p m; intro i hi
      rw [basePDigit_fromBaseP p hp m _ i hi, Nat.mod_mod, Nat.mod_mod, mod_add_right_mod]
      have hd : basePDigit p a.val i < p := Nat.mod_lt _ (by omega)
      have : basePDigit p a.val i + (p - basePDigit p a.val i) = p := by omega
      rw [this, Nat.mod_self, Nat.zero_mod]
    rw [h1, fromBaseP_zero]

/-- **Infinite Family of Odd-Modulus Extraspecial Heisenberg Groups `p_+^{1+2d}`** (order `p^{2d+1}`):
    On `(x, y, z) ∈ (Z/pZ)^d × (Z/pZ)^d × (Z/pZ)`:
    `(x1, y1, z1) * (x2, y2, z2) = (x1 + x2, y1 + y2, z1 + z2 + ⟨x1, y2⟩ mod p)`. -/
def oddHeisGroup (p d : Nat) (hp : 1 ≤ p) : FinGroup (p ^ (2 * d + 1)) where
  mul x y :=
    ⟨fromBaseP p (2 * d + 1) (fun i =>
       if i = 2 * d then
         (basePDigit p x.val (2 * d) + basePDigit p y.val (2 * d) + dotMod p d x.val y.val) % p
       else
         (basePDigit p x.val i + basePDigit p y.val i) % p),
     fromBaseP_lt p hp (2 * d + 1) _⟩
  one := ⟨0, Nat.pow_pos (by omega)⟩
  inv x :=
    ⟨fromBaseP p (2 * d + 1) (fun i =>
       if i = 2 * d then
         (p - basePDigit p x.val (2 * d) + dotMod p d x.val x.val) % p
       else
         (p - basePDigit p x.val i) % p),
     fromBaseP_lt p hp (2 * d + 1) _⟩
  mul_assoc a b c := by
    apply Fin.ext
    dsimp only
    apply fromBaseP_congr p (2 * d + 1)
    intro i hi
    have hxy_dig : ∀ j, j < 2 * d →
        basePDigit p (fromBaseP p (2 * d + 1) (fun t =>
          if t = 2 * d then (basePDigit p a.val (2 * d) + basePDigit p b.val (2 * d) + dotMod p d a.val b.val) % p
          else (basePDigit p a.val t + basePDigit p b.val t) % p)) j =
        (basePDigit p a.val j + basePDigit p b.val j) % p := by
      intro j hj
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.mod_mod]
    have hyz_dig : ∀ j, j < 2 * d →
        basePDigit p (fromBaseP p (2 * d + 1) (fun t =>
          if t = 2 * d then (basePDigit p b.val (2 * d) + basePDigit p c.val (2 * d) + dotMod p d b.val c.val) % p
          else (basePDigit p b.val t + basePDigit p c.val t) % p)) j =
        (basePDigit p b.val j + basePDigit p c.val j) % p := by
      intro j hj
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.mod_mod]
    if h2d : i = 2 * d then
      subst h2d
      simp only [↓reduceIte, Nat.mod_mod]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega),
          basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
      simp only [↓reduceIte, Nat.mod_mod]
      have hdotL := dotMod_add_left p d a.val b.val _ c.val (fun j hj => hxy_dig j (by omega))
      have hdotR := dotMod_add_right p d a.val b.val c.val _ (fun j hj => hyz_dig (d + j) (by omega))
      rw [← mod_add_right_mod p _ (dotMod p d _ c.val), hdotL, mod_add_right_mod]
      rw [Nat.add_assoc, mod_add_left_mod]
      symm
      rw [← mod_add_right_mod p _ (dotMod p d a.val _), hdotR, mod_add_right_mod]
      rw [Nat.add_assoc, ← mod_add_right_mod p (basePDigit p a.val (2 * d)), mod_add_left_mod, mod_add_right_mod]
      congr 1; omega
    else
      simp only [h2d, ↓reduceIte, Nat.mod_mod]
      rw [hxy_dig i (by omega), hyz_dig i (by omega)]
      rw [mod_add_left_mod, mod_add_right_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext; dsimp only
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (basePDigit p 0 (2 * d) + basePDigit p a.val (2 * d) + dotMod p d 0 a.val) % p
                else (basePDigit p 0 i + basePDigit p a.val i) % p) =
              fromBaseP p (2 * d + 1) (basePDigit p a.val) := by
      apply fromBaseP_congr p (2 * d + 1); intro i _
      if h2d : i = 2 * d then
        subst h2d; simp [dotMod_zero_left, basePDigit]
      else
        simp [h2d, basePDigit]
    rw [h1, fromBaseP_basePDigit p hp (2 * d + 1) a.val a.isLt]
  mul_one a := by
    apply Fin.ext; dsimp only
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (basePDigit p a.val (2 * d) + basePDigit p 0 (2 * d) + dotMod p d a.val 0) % p
                else (basePDigit p a.val i + basePDigit p 0 i) % p) =
              fromBaseP p (2 * d + 1) (basePDigit p a.val) := by
      apply fromBaseP_congr p (2 * d + 1); intro i _
      if h2d : i = 2 * d then
        subst h2d; simp [dotMod_zero_right, basePDigit]
      else
        simp [h2d, basePDigit]
    rw [h1, fromBaseP_basePDigit p hp (2 * d + 1) a.val a.isLt]
  inv_mul a := by
    apply Fin.ext; dsimp only
    let ainv := fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (p - basePDigit p a.val (2 * d) + dotMod p d a.val a.val) % p
      else (p - basePDigit p a.val i) % p)
    have hdig : ∀ j, j < 2 * d → basePDigit p ainv j = (p - basePDigit p a.val j) % p := by
      intro j hj
      dsimp only [ainv]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.mod_mod]
    have hdot := (dotMod_neg_self p d a.val ainv hp
      (fun j hj => hdig j (by omega)) (fun j hj => hdig (d + j) (by omega))).1
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (basePDigit p ainv (2 * d) + basePDigit p a.val (2 * d) + dotMod p d ainv a.val) % p
                else (basePDigit p ainv i + basePDigit p a.val i) % p) =
              fromBaseP p (2 * d + 1) (fun _ => 0) := by
      apply fromBaseP_congr p (2 * d + 1); intro i hi
      if h2d : i = 2 * d then
        subst h2d
        simp only [↓reduceIte, Nat.mod_mod]
        have h2da : basePDigit p ainv (2 * d) = (p - basePDigit p a.val (2 * d) + dotMod p d a.val a.val) % p := by
          dsimp only [ainv]
          rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
          simp only [↓reduceIte, Nat.mod_mod]
        rw [h2da, ← mod_add_right_mod p _ (dotMod p d ainv a.val), hdot, mod_add_right_mod]
        rw [Nat.add_assoc, mod_add_left_mod]
        have hza : basePDigit p a.val (2 * d) < p := Nat.mod_lt _ (by omega)
        have hrearr : p - basePDigit p a.val (2 * d) + dotMod p d a.val a.val +
                      (basePDigit p a.val (2 * d) + (p - dotMod p d a.val a.val % p)) =
                      p + (dotMod p d a.val a.val + (p - dotMod p d a.val a.val % p)) := by omega
        rw [hrearr, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, mod_sub_cancel p _ hp, Nat.zero_mod]
      else
        simp only [h2d, ↓reduceIte, Nat.mod_mod]
        rw [hdig i (by omega), mod_add_left_mod]
        have hd : basePDigit p a.val i < p := Nat.mod_lt _ (by omega)
        have : p - basePDigit p a.val i + basePDigit p a.val i = p := by omega
        rw [this, Nat.mod_self, Nat.zero_mod]
    rw [h1, fromBaseP_zero]
  mul_inv a := by
    apply Fin.ext; dsimp only
    let ainv := fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (p - basePDigit p a.val (2 * d) + dotMod p d a.val a.val) % p
      else (p - basePDigit p a.val i) % p)
    have hdig : ∀ j, j < 2 * d → basePDigit p ainv j = (p - basePDigit p a.val j) % p := by
      intro j hj
      dsimp only [ainv]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.mod_mod]
    have hdot := (dotMod_neg_self p d a.val ainv hp
      (fun j hj => hdig j (by omega)) (fun j hj => hdig (d + j) (by omega))).2
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (basePDigit p a.val (2 * d) + basePDigit p ainv (2 * d) + dotMod p d a.val ainv) % p
                else (basePDigit p a.val i + basePDigit p ainv i) % p) =
              fromBaseP p (2 * d + 1) (fun _ => 0) := by
      apply fromBaseP_congr p (2 * d + 1); intro i hi
      if h2d : i = 2 * d then
        subst h2d
        simp only [↓reduceIte, Nat.mod_mod]
        have h2da : basePDigit p ainv (2 * d) = (p - basePDigit p a.val (2 * d) + dotMod p d a.val a.val) % p := by
          dsimp only [ainv]
          rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
          simp only [↓reduceIte, Nat.mod_mod]
        rw [h2da, ← mod_add_right_mod p _ (dotMod p d a.val ainv), hdot, mod_add_right_mod]
        rw [Nat.add_assoc, ← mod_add_right_mod p (basePDigit p a.val (2 * d)), mod_add_left_mod, mod_add_right_mod]
        have hza : basePDigit p a.val (2 * d) < p := Nat.mod_lt _ (by omega)
        have hrearr : basePDigit p a.val (2 * d) + ((p - basePDigit p a.val (2 * d) + dotMod p d a.val a.val) +
                      (p - dotMod p d a.val a.val % p)) =
                      p + (dotMod p d a.val a.val + (p - dotMod p d a.val a.val % p)) := by omega
        rw [hrearr, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, mod_sub_cancel p _ hp, Nat.zero_mod]
      else
        simp only [h2d, ↓reduceIte, Nat.mod_mod]
        rw [hdig i (by omega), mod_add_right_mod]
        have hd : basePDigit p a.val i < p := Nat.mod_lt _ (by omega)
        have : basePDigit p a.val i + (p - basePDigit p a.val i) = p := by omega
        rw [this, Nat.mod_self, Nat.zero_mod]
    rw [h1, fromBaseP_zero]

/-- Explicit quadratic shear bijection `φ(x, y, z) = (x, y, z - (h + 1) ⟨x, y⟩ mod p)` directly
    mapping `oddHeisGroup (2*h+1) d` onto `vecModGroup (2*h+1) (2*d+1)` as a **direct all-`k`
    hypergraph isomorphism** (via Baer)!
    Wait: even cleaner, verify directly that `oddHeisGroup` is class 2 with commutator
    `[u, v] = (0, 0, ⟨u_x, v_y⟩ - ⟨v_x, u_y⟩ mod p)`, central halving `z ↦ z^{h+1}`, AND
    the shear `φ` is a `FinGroupIso (baerGroup (oddHeisGroup ...)) (vecModGroup ...)`! -/
private def centralElem (p d : Nat) (hp : 1 ≤ p) (c : Nat) : Fin (p ^ (2 * d + 1)) :=
  ⟨fromBaseP p (2 * d + 1) (fun i => if i = 2 * d then c % p else 0),
   fromBaseP_lt p hp (2 * d + 1) _⟩

private theorem centralElem_isCentral (p d : Nat) (hp : 1 ≤ p) (c : Nat) :
    IsCentral (oddHeisGroup p d hp) (centralElem p d hp c) := by
  intro x
  let z := centralElem p d hp c
  have hcz : ∀ j, j < 2 * d → basePDigit p z.val j = 0 := by
    intro j hj
    dsimp only [z, centralElem]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
    have hne : j ≠ 2 * d := by omega
    simp only [hne, ↓reduceIte, Nat.zero_mod]
  have hdot1 : dotMod p d z.val x.val = 0 := by
    rw [dotMod_congr_left p d _ 0 x.val (fun j hj => by
      rw [hcz j (by omega)]; simp only [basePDigit, Nat.zero_div, Nat.zero_mod])]
    exact dotMod_zero_left p d x.val
  have hdot2 : dotMod p d x.val z.val = 0 := by
    rw [dotMod_congr_right p d x.val _ 0 (fun j hj => by
      rw [hcz (d + j) (by omega)]; simp only [basePDigit, Nat.zero_div, Nat.zero_mod])]
    exact dotMod_zero_right p d x.val
  apply Fin.ext
  change fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p z.val (2 * d) + basePDigit p x.val (2 * d) + dotMod p d z.val x.val) % p
      else (basePDigit p z.val i + basePDigit p x.val i) % p) =
    fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p x.val (2 * d) + basePDigit p z.val (2 * d) + dotMod p d x.val z.val) % p
      else (basePDigit p x.val i + basePDigit p z.val i) % p)
  apply fromBaseP_congr p (2 * d + 1); intro i hi
  if h2d : i = 2 * d then
    subst h2d; simp only [↓reduceIte, hdot1, hdot2, Nat.add_zero, Nat.mod_mod]
    congr 1; omega
  else
    simp only [h2d, ↓reduceIte, hcz i (by omega), Nat.zero_add, Nat.add_zero, Nat.mod_mod]

/-- Exact commutator formula in `oddHeisGroup p d`: `[x, y] = centralElem (⟨x, y⟩ - ⟨y, x⟩)`. -/
private theorem oddHeis_gcomm_eq (p d : Nat) (hp : 1 ≤ p) (x y : Fin (p ^ (2 * d + 1))) :
    gcomm (oddHeisGroup p d hp) x y =
      centralElem p d hp (dotMod p d x.val y.val + (p - dotMod p d y.val x.val % p)) := by
  let G := oddHeisGroup p d hp
  let z := centralElem p d hp (dotMod p d x.val y.val + (p - dotMod p d y.val x.val % p))
  apply G.mul_left_cancel (a := G.mul y x)
  rw [swap_mul_comm]
  have hcz : ∀ j, j < 2 * d → basePDigit p z.val j = 0 := by
    intro j hj
    dsimp only [z, centralElem]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
    have hne : j ≠ 2 * d := by omega
    simp only [hne, ↓reduceIte, Nat.zero_mod]
  have hdot0 : dotMod p d (G.mul y x).val z.val = 0 := by
    rw [dotMod_congr_right p d (G.mul y x).val z.val 0 (fun j hj => by
      rw [hcz (d + j) (by omega)]; simp only [basePDigit, Nat.zero_div, Nat.zero_mod])]
    exact dotMod_zero_right p d (G.mul y x).val
  have hz2d : basePDigit p z.val (2 * d) = (dotMod p d x.val y.val + (p - dotMod p d y.val x.val % p)) % p := by
    dsimp only [z, centralElem]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
    simp only [↓reduceIte, Nat.mod_mod]
  have hyx_dig : ∀ j, j < 2 * d → basePDigit p (G.mul y x).val j = (basePDigit p y.val j + basePDigit p x.val j) % p := by
    intro j hj
    dsimp only [G, oddHeisGroup]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
    have hne : j ≠ 2 * d := by omega
    simp only [hne, ↓reduceIte, Nat.mod_mod]
  have hyx_2d : basePDigit p (G.mul y x).val (2 * d) =
      (basePDigit p y.val (2 * d) + basePDigit p x.val (2 * d) + dotMod p d y.val x.val) % p := by
    dsimp only [G, oddHeisGroup]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
    simp only [↓reduceIte, Nat.mod_mod]
  apply Fin.ext
  change fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p x.val (2 * d) + basePDigit p y.val (2 * d) + dotMod p d x.val y.val) % p
      else (basePDigit p x.val i + basePDigit p y.val i) % p) =
    fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p (G.mul y x).val (2 * d) + basePDigit p z.val (2 * d) + dotMod p d (G.mul y x).val z.val) % p
      else (basePDigit p (G.mul y x).val i + basePDigit p z.val i) % p)
  apply fromBaseP_congr p (2 * d + 1); intro i hi
  if h2d : i = 2 * d then
    subst h2d
    simp only [↓reduceIte, hdot0, Nat.add_zero, Nat.mod_mod]
    rw [hyx_2d, hz2d, mod_add_left_mod, mod_add_right_mod]
    have hrearr : basePDigit p y.val (2 * d) + basePDigit p x.val (2 * d) + dotMod p d y.val x.val +
                  (dotMod p d x.val y.val + (p - dotMod p d y.val x.val % p)) =
                  (basePDigit p x.val (2 * d) + basePDigit p y.val (2 * d) + dotMod p d x.val y.val) +
                  (dotMod p d y.val x.val + (p - dotMod p d y.val x.val % p)) := by omega
    symm
    rw [hrearr, Nat.add_mod, mod_sub_cancel p _ hp, Nat.add_zero, Nat.mod_mod]
  else
    simp only [h2d, ↓reduceIte, hyx_dig i (by omega), hcz i (by omega), Nat.add_zero, Nat.mod_mod]
    congr 1; omega

/-- `oddHeisGroup p d` has nilpotency class `≤ 2` for EVERY `p ≥ 1, d ≥ 1`. -/
theorem oddHeis_isClass2 (p d : Nat) (hp : 1 ≤ p) : IsClass2 (oddHeisGroup p d hp) := by
  intro x y
  rw [oddHeis_gcomm_eq]
  exact centralElem_isCentral p d hp _

private theorem oddHeis_central_mul (p d : Nat) (hp : 1 ≤ p) (c1 c2 : Nat) :
    (oddHeisGroup p d hp).mul (centralElem p d hp c1) (centralElem p d hp c2) =
      centralElem p d hp (c1 + c2) := by
  let z1 := centralElem p d hp c1
  let z2 := centralElem p d hp c2
  have hcz : ∀ c j, j < 2 * d → basePDigit p (centralElem p d hp c).val j = 0 := by
    intro c j hj
    dsimp only [centralElem]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
    have hne : j ≠ 2 * d := by omega
    simp only [hne, ↓reduceIte, Nat.zero_mod]
  have hdot : dotMod p d z1.val z2.val = 0 := by
    rw [dotMod_congr_left p d z1.val 0 z2.val (fun j hj => by
      rw [hcz c1 j (by omega)]; simp only [basePDigit, Nat.zero_div, Nat.zero_mod])]
    exact dotMod_zero_left p d z2.val
  have h2d_eq : ∀ c, basePDigit p (centralElem p d hp c).val (2 * d) = c % p := by
    intro c; dsimp only [centralElem]
    rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
    simp only [↓reduceIte, Nat.mod_mod]
  apply Fin.ext
  change fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p z1.val (2 * d) + basePDigit p z2.val (2 * d) + dotMod p d z1.val z2.val) % p
      else (basePDigit p z1.val i + basePDigit p z2.val i) % p) =
    fromBaseP p (2 * d + 1) (fun i => if i = 2 * d then (c1 + c2) % p else 0)
  apply fromBaseP_congr p (2 * d + 1); intro i hi
  if h2d : i = 2 * d then
    subst h2d; simp only [↓reduceIte, hdot, Nat.add_zero, Nat.mod_mod]
    rw [h2d_eq c1, h2d_eq c2, mod_add_left_mod, mod_add_right_mod]
  else
    simp only [h2d, ↓reduceIte, Nat.mod_mod]
    rw [hcz c1 i (by omega), hcz c2 i (by omega), Nat.add_zero, Nat.zero_mod]

private theorem oddHeis_central_gpow (p d : Nat) (hp : 1 ≤ p) (c m : Nat) :
    gpow (oddHeisGroup p d hp) (centralElem p d hp c) m = centralElem p d hp (m * c) := by
  induction m with
  | zero =>
    apply Fin.ext
    change 0 = fromBaseP p (2 * d + 1) (fun i => if i = 2 * d then (0 * c) % p else 0)
    have h1 : fromBaseP p (2 * d + 1) (fun i => if i = 2 * d then (0 * c) % p else 0) =
              fromBaseP p (2 * d + 1) (fun _ => 0) := by
      apply fromBaseP_congr p (2 * d + 1); intro i _; split <;> simp
    rw [h1, fromBaseP_zero]
  | succ k ih =>
    simp only [gpow]
    rw [ih, oddHeis_central_mul]
    exact congrArg (centralElem p d hp) (by rw [Nat.succ_mul])

/-- Every central element `z` of `oddHeisGroup p d` (when `p = 2*h + 1` and `d ≥ 1`) has `x = y = 0`,
    hence `z = centralElem c` and `z^p = 1`. Even simpler: directly verify `z^p = 1` for EVERY
    element `z` of `oddHeisGroup (2*h + 1) d` (exponent `p`!) — wait: let's prove `z^p = 1`
    for EVERY `z` via the closed form `z^m = (m x, m y, m z + m(m-1)/2 ⟨x, y⟩)`! -/
private theorem oddHeis_gpow_all (p d : Nat) (hp : 1 ≤ p) (a : Fin (p ^ (2 * d + 1))) (m : Nat) :
    (gpow (oddHeisGroup p d hp) a m).val =
      fromBaseP p (2 * d + 1) (fun i =>
        if i = 2 * d then
          (m * basePDigit p a.val (2 * d) + (m * (m - 1) / 2) * dotMod p d a.val a.val) % p
        else
          (m * basePDigit p a.val i) % p) := by
  induction m with
  | zero =>
    dsimp only [gpow, oddHeisGroup]
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (0 * basePDigit p a.val (2 * d) + (0 * (0 - 1) / 2) * dotMod p d a.val a.val) % p
                else (0 * basePDigit p a.val i) % p) =
              fromBaseP p (2 * d + 1) (fun _ => 0) := by
      apply fromBaseP_congr p (2 * d + 1); intro i _; split <;> simp
    rw [h1, fromBaseP_zero]
  | succ k ih =>
    let ak := gpow (oddHeisGroup p d hp) a k
    change fromBaseP p (2 * d + 1) (fun i =>
        if i = 2 * d then (basePDigit p ak.val (2 * d) + basePDigit p a.val (2 * d) + dotMod p d ak.val a.val) % p
        else (basePDigit p ak.val i + basePDigit p a.val i) % p) = _
    apply fromBaseP_congr p (2 * d + 1); intro i hi
    have hdig : ∀ j, j < 2 * d →
        basePDigit p ak.val j = (k * basePDigit p a.val j) % p := by
      intro j hj
      dsimp only [ak]; rw [ih, basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.mod_mod]
    if h2d : i = 2 * d then
      subst h2d; simp only [↓reduceIte, Nat.mod_mod]
      have hdot_k : dotMod p d ak.val a.val % p =
                    (k * dotMod p d a.val a.val) % p := by
        dsimp only [ak]
        clear ih hdig ak
        induction k with
        | zero =>
          simp only [gpow, oddHeisGroup, dotMod_zero_left, Nat.zero_mul]
        | succ r ihr =>
          have hadd := dotMod_add_left p d (gpow (oddHeisGroup p d hp) a r).val a.val
                         (gpow (oddHeisGroup p d hp) a (r + 1)).val a.val (fun j hj => by
            let ar := gpow (oddHeisGroup p d hp) a r
            change basePDigit p (fromBaseP p (2 * d + 1) (fun t =>
              if t = 2 * d then (basePDigit p ar.val (2 * d) + basePDigit p a.val (2 * d) + dotMod p d ar.val a.val) % p
              else (basePDigit p ar.val t + basePDigit p a.val t) % p)) j = _
            rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
            have hne : j ≠ 2 * d := by omega
            simp only [hne, ↓reduceIte, Nat.mod_mod]; rfl)
          rw [hadd, Nat.add_mod, ihr, ← Nat.add_mod]
          exact congrArg (· % p) (Nat.succ_mul r _).symm
      have h2dk : basePDigit p ak.val (2 * d) =
                  (k * basePDigit p a.val (2 * d) + (k * (k - 1) / 2) * dotMod p d a.val a.val) % p := by
        dsimp only [ak]; rw [ih, basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
        simp only [↓reduceIte, Nat.mod_mod]
      rw [← mod_add_right_mod p _ (dotMod p d ak.val a.val), hdot_k, mod_add_right_mod]
      rw [h2dk, Nat.add_assoc, mod_add_left_mod]
      have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
        cases k with
        | zero => decide
        | succ r =>
          have heq2 : (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1) := by
            have h1 : (r + 1) * r + 2 * (r + 1) = (r + 1) * (r + 2) := by
              rw [Nat.mul_comm 2 (r + 1), ← Nat.mul_add]
            rw [h1, Nat.mul_comm]
          have hdiv : ((r + 1) * r + 2 * (r + 1)) / 2 = (r + 1) * r / 2 + (r + 1) := by
            rw [Nat.mul_comm 2 (r + 1), Nat.add_mul_div_right _ _ (by decide)]
          have : r + 1 - 1 = r := by omega
          rw [this, ← hdiv, heq2]
      congr 1
      have hk1 : k + 1 - 1 = k := by omega
      have hdm := Nat.add_mul (k * (k - 1) / 2) k (dotMod p d a.val a.val)
      have hsm := Nat.succ_mul k (basePDigit p a.val (2 * d))
      rw [hk1, ← htri, hdm, hsm]
      omega
    else
      simp only [h2d, ↓reduceIte, Nat.mod_mod]
      rw [hdig i (by omega), mod_add_left_mod]
      exact congrArg (· % p) (Nat.succ_mul k _).symm

/-- Every element of `oddHeisGroup (2*h + 1) d` has order dividing `2*h + 1`! -/
theorem oddHeis_exponent_p (h d : Nat) (a : Fin ((2 * h + 1) ^ (2 * d + 1))) :
    gpow (oddHeisGroup (2 * h + 1) d (by omega)) a (2 * h + 1) =
      (oddHeisGroup (2 * h + 1) d (by omega)).one := by
  let p := 2 * h + 1
  apply Fin.ext
  rw [oddHeis_gpow_all p d (by omega) a p]
  dsimp only [oddHeisGroup]
  have htri : p * (p - 1) / 2 = p * h := by
    have : p - 1 = 2 * h := by dsimp only [p]; omega
    rw [this, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have h1 : fromBaseP p (2 * d + 1) (fun i =>
              if i = 2 * d then (p * basePDigit p a.val (2 * d) + (p * (p - 1) / 2) * dotMod p d a.val a.val) % p
              else (p * basePDigit p a.val i) % p) =
            fromBaseP p (2 * d + 1) (fun _ => 0) := by
    apply fromBaseP_congr p (2 * d + 1); intro i _
    if h2d : i = 2 * d then
      subst h2d; simp only [↓reduceIte, htri, Nat.mod_mod]
      rw [Nat.mul_assoc p h, ← Nat.mul_add, Nat.mul_mod_right, Nat.zero_mod]
    else
      simp only [h2d, ↓reduceIte, Nat.mul_mod_right, Nat.zero_mod]
  rw [h1, fromBaseP_zero]

/-- Canonical central halving for `oddHeisGroup (2*h + 1) d`. -/
theorem oddHeis_halving (h d : Nat) :
    HasCentralHalving (oddHeisGroup (2 * h + 1) d (by omega))
      (fun z => gpow (oddHeisGroup (2 * h + 1) d (by omega)) z (h + 1)) :=
  odd_central_exponent_halving (oddHeisGroup (2 * h + 1) d (by omega)) h
    (fun z _ => oddHeis_exponent_p h d z)

/-- **MAIN THEOREM 2 — Exact All-Odd-Modulus Extraspecial Baer Isomorphism:**
    For EVERY odd `p = 2*h + 1 ≥ 3` and EVERY `d ≥ 1`, the Baer abelian group of
    `p_+^{1+2d}` is explicitly group-isomorphic to `(Z / pZ)^{2d+1}` via the quadratic
    shear `φ(x, y, z) = (x, y, z + h * ⟨x, y⟩ mod p)` (since `h ≡ -(h+1) (mod 2h+1)`!). -/
def oddHeis_baer_iso_vec (h d : Nat) :
    FinGroupIso
      (baerGroup (oddHeisGroup (2 * h + 1) d (by omega))
        (fun z => gpow (oddHeisGroup (2 * h + 1) d (by omega)) z (h + 1))
        (oddHeis_isClass2 (2 * h + 1) d (by omega))
        (oddHeis_halving h d))
      (vecModGroup (2 * h + 1) (2 * d + 1) (by omega)) where
  toFun u :=
    let p := 2 * h + 1
    ⟨fromBaseP p (2 * d + 1) (fun i =>
       if i = 2 * d then (basePDigit p u.val (2 * d) + h * dotMod p d u.val u.val) % p
       else basePDigit p u.val i),
     fromBaseP_lt p (by omega) (2 * d + 1) _⟩
  invFun v :=
    let p := 2 * h + 1
    ⟨fromBaseP p (2 * d + 1) (fun i =>
       if i = 2 * d then (basePDigit p v.val (2 * d) + (h + 1) * dotMod p d v.val v.val) % p
       else basePDigit p v.val i),
     fromBaseP_lt p (by omega) (2 * d + 1) _⟩
  left_inv u := by
    let p := 2 * h + 1
    have hp : 1 ≤ p := by dsimp only [p]; omega
    apply Fin.ext; dsimp only
    let w := fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p u.val (2 * d) + h * dotMod p d u.val u.val) % p
      else basePDigit p u.val i)
    have hdig : ∀ j, j < 2 * d → basePDigit p w j = basePDigit p u.val j := by
      intro j hj
      dsimp only [w]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have hdot : dotMod p d w w = dotMod p d u.val u.val := by
      rw [dotMod_congr_left p d w u.val w (fun j hj => hdig j (by omega)),
          dotMod_congr_right p d u.val w u.val (fun j hj => hdig (d + j) (by omega))]
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (basePDigit p w (2 * d) + (h + 1) * dotMod p d w w) % p
                else basePDigit p w i) =
              fromBaseP p (2 * d + 1) (basePDigit p u.val) := by
      apply fromBaseP_congr p (2 * d + 1); intro i hi
      if h2d : i = 2 * d then
        subst h2d; simp only [↓reduceIte, hdot, Nat.mod_mod]
        have hw2d : basePDigit p w (2 * d) = (basePDigit p u.val (2 * d) + h * dotMod p d u.val u.val) % p := by
          dsimp only [w]
          rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
          simp only [↓reduceIte, Nat.mod_mod]
        rw [hw2d, mod_add_left_mod]
        have hsum : basePDigit p u.val (2 * d) + h * dotMod p d u.val u.val + (h + 1) * dotMod p d u.val u.val =
                    basePDigit p u.val (2 * d) + p * dotMod p d u.val u.val := by
          have h1 : h * dotMod p d u.val u.val + (h + 1) * dotMod p d u.val u.val =
                    (h + (h + 1)) * dotMod p d u.val u.val := (Nat.add_mul h (h + 1) _).symm
          have h2 : h + (h + 1) = p := by dsimp only [p]; omega
          rw [Nat.add_assoc, h1, h2]
        rw [hsum, Nat.add_mul_mod_self_left]
      else
        simp only [h2d, ↓reduceIte, hdig i (by omega)]
    rw [h1, fromBaseP_basePDigit p hp (2 * d + 1) u.val u.isLt]
  right_inv v := by
    let p := 2 * h + 1
    have hp : 1 ≤ p := by dsimp only [p]; omega
    apply Fin.ext; dsimp only
    let w := fromBaseP p (2 * d + 1) (fun i =>
      if i = 2 * d then (basePDigit p v.val (2 * d) + (h + 1) * dotMod p d v.val v.val) % p
      else basePDigit p v.val i)
    have hdig : ∀ j, j < 2 * d → basePDigit p w j = basePDigit p v.val j := by
      intro j hj
      dsimp only [w]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have hdot : dotMod p d w w = dotMod p d v.val v.val := by
      rw [dotMod_congr_left p d w v.val w (fun j hj => hdig j (by omega)),
          dotMod_congr_right p d v.val w v.val (fun j hj => hdig (d + j) (by omega))]
    have h1 : fromBaseP p (2 * d + 1) (fun i =>
                if i = 2 * d then (basePDigit p w (2 * d) + h * dotMod p d w w) % p
                else basePDigit p w i) =
              fromBaseP p (2 * d + 1) (basePDigit p v.val) := by
      apply fromBaseP_congr p (2 * d + 1); intro i hi
      if h2d : i = 2 * d then
        subst h2d; simp only [↓reduceIte, hdot, Nat.mod_mod]
        have hw2d : basePDigit p w (2 * d) = (basePDigit p v.val (2 * d) + (h + 1) * dotMod p d v.val v.val) % p := by
          dsimp only [w]
          rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
          simp only [↓reduceIte, Nat.mod_mod]
        rw [hw2d, mod_add_left_mod]
        have hsum : basePDigit p v.val (2 * d) + (h + 1) * dotMod p d v.val v.val + h * dotMod p d v.val v.val =
                    basePDigit p v.val (2 * d) + p * dotMod p d v.val v.val := by
          have h1 : (h + 1) * dotMod p d v.val v.val + h * dotMod p d v.val v.val =
                    ((h + 1) + h) * dotMod p d v.val v.val := (Nat.add_mul (h + 1) h _).symm
          have h2 : (h + 1) + h = p := by dsimp only [p]; omega
          rw [Nat.add_assoc, h1, h2]
        rw [hsum, Nat.add_mul_mod_self_left]
      else
        simp only [h2d, ↓reduceIte, hdig i (by omega)]
    rw [h1, fromBaseP_basePDigit p hp (2 * d + 1) v.val v.isLt]
  map_mul x y := by
    let p := 2 * h + 1
    have hp : 1 ≤ p := by dsimp only [p]; omega
    let G := oddHeisGroup p d hp
    apply Fin.ext; dsimp only [baerGroup, baerMul, vecModGroup]
    -- Compute the Baer product xy · [y, x]^{h+1} explicitly!
    have hcomm : gcomm G y x = centralElem p d hp (dotMod p d y.val x.val + (p - dotMod p d x.val y.val % p)) :=
      oddHeis_gcomm_eq p d hp y x
    have hhalf : gpow G (gcomm G y x) (h + 1) =
                 centralElem p d hp ((h + 1) * (dotMod p d y.val x.val + (p - dotMod p d x.val y.val % p))) := by
      rw [hcomm, oddHeis_central_gpow]
    let prod := G.mul (G.mul x y) (gpow G (gcomm G y x) (h + 1))
    let zc := centralElem p d hp ((h + 1) * (dotMod p d y.val x.val + (p - dotMod p d x.val y.val % p)))
    have hprod_eq : prod = G.mul (G.mul x y) zc := by dsimp only [prod, zc]; rw [hhalf]
    have hcz : ∀ j, j < 2 * d → basePDigit p zc.val j = 0 := by
      intro j hj
      dsimp only [zc, centralElem]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.zero_mod]
    have hzc2d : basePDigit p zc.val (2 * d) =
        ((h + 1) * (dotMod p d y.val x.val + (p - dotMod p d x.val y.val % p))) % p := by
      dsimp only [zc, centralElem]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
      simp only [↓reduceIte, Nat.mod_mod]
    have hdot0 : dotMod p d (G.mul x y).val zc.val = 0 := by
      rw [dotMod_congr_right p d (G.mul x y).val zc.val 0 (fun j hj => by
        rw [hcz (d + j) (by omega)]; simp only [basePDigit, Nat.zero_div, Nat.zero_mod])]
      exact dotMod_zero_right p d (G.mul x y).val
    have hxy_dig : ∀ j, j < 2 * d →
        basePDigit p (G.mul x y).val j = (basePDigit p x.val j + basePDigit p y.val j) % p := by
      intro j hj
      dsimp only [G, oddHeisGroup]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
      have hne : j ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte, Nat.mod_mod]
    have hxy_2d : basePDigit p (G.mul x y).val (2 * d) =
        (basePDigit p x.val (2 * d) + basePDigit p y.val (2 * d) + dotMod p d x.val y.val) % p := by
      dsimp only [G, oddHeisGroup]
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
      simp only [↓reduceIte, Nat.mod_mod]
    have hprod_dig : ∀ j, j < 2 * d →
        basePDigit p prod.val j = (basePDigit p x.val j + basePDigit p y.val j) % p := by
      intro j hj
      rw [hprod_eq]
      have hm : basePDigit p (G.mul (G.mul x y) zc).val j =
                (basePDigit p (G.mul x y).val j + basePDigit p zc.val j) % p := by
        dsimp only [G, oddHeisGroup]
        rw [basePDigit_fromBaseP p hp (2 * d + 1) _ j (by omega)]
        have hne : j ≠ 2 * d := by omega
        simp only [hne, ↓reduceIte, Nat.mod_mod]
      rw [hm, hxy_dig j hj, hcz j hj, Nat.add_zero, Nat.mod_mod]
    have hprod_2d : basePDigit p prod.val (2 * d) =
        (basePDigit p x.val (2 * d) + basePDigit p y.val (2 * d) + dotMod p d x.val y.val +
         (h + 1) * (dotMod p d y.val x.val + (p - dotMod p d x.val y.val % p))) % p := by
      rw [hprod_eq]
      have hm : basePDigit p (G.mul (G.mul x y) zc).val (2 * d) =
                (basePDigit p (G.mul x y).val (2 * d) + basePDigit p zc.val (2 * d) + dotMod p d (G.mul x y).val zc.val) % p := by
        dsimp only [G, oddHeisGroup]
        rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
        simp only [↓reduceIte, Nat.mod_mod]
      rw [hm, hdot0, Nat.add_zero, hxy_2d, hzc2d, mod_add_left_mod, mod_add_right_mod]
    -- Expand ⟨x + y, x + y⟩ = ⟨x, x⟩ + ⟨x, y⟩ + ⟨y, x⟩ + ⟨y, y⟩ (mod p):
    have hdot_prod : dotMod p d prod.val prod.val % p =
        (dotMod p d x.val x.val + dotMod p d x.val y.val +
         dotMod p d y.val x.val + dotMod p d y.val y.val) % p := by
      have h1 := dotMod_add_left p d x.val y.val prod.val prod.val (fun j hj => hprod_dig j (by omega))
      have h2 := dotMod_add_right p d x.val x.val y.val prod.val (fun j hj => hprod_dig (d + j) (by omega))
      have h3 := dotMod_add_right p d y.val x.val y.val prod.val (fun j hj => hprod_dig (d + j) (by omega))
      rw [h1, Nat.add_mod, h2, h3, ← Nat.add_mod]
      congr 1; omega
    apply fromBaseP_congr p (2 * d + 1); intro i hi
    if h2d : i = 2 * d then
      subst h2d
      simp only [↓reduceIte]
      change ((basePDigit p prod.val (2 * d) + h * dotMod p d prod.val prod.val) % p) % p =
             ((basePDigit p (fromBaseP p (2 * d + 1) (fun j =>
                 if j = 2 * d then (basePDigit p x.val (2 * d) + h * dotMod p d x.val x.val) % p
                 else basePDigit p x.val j)) (2 * d) +
               basePDigit p (fromBaseP p (2 * d + 1) (fun j =>
                 if j = 2 * d then (basePDigit p y.val (2 * d) + h * dotMod p d y.val y.val) % p
                 else basePDigit p y.val j)) (2 * d)) % p) % p
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega),
          basePDigit_fromBaseP p hp (2 * d + 1) _ (2 * d) (by omega)]
      simp only [↓reduceIte, Nat.mod_mod]
      rw [hprod_2d, mod_add_left_mod, ← mod_add_right_mod p _ (h * dotMod p d prod.val prod.val),
          Nat.mul_mod h (dotMod p d prod.val prod.val), hdot_prod, ← Nat.mul_mod, mod_add_right_mod]
      rw [mod_add_left_mod, mod_add_right_mod]
      have hrearr :
          basePDigit p x.val (2 * d) + basePDigit p y.val (2 * d) + dotMod p d x.val y.val +
            (h + 1) * (dotMod p d y.val x.val + (p - dotMod p d x.val y.val % p)) +
            h * (dotMod p d x.val x.val + dotMod p d x.val y.val + dotMod p d y.val x.val + dotMod p d y.val y.val) =
          (basePDigit p x.val (2 * d) + h * dotMod p d x.val x.val +
            (basePDigit p y.val (2 * d) + h * dotMod p d y.val y.val)) +
          (h + 1) * (dotMod p d x.val y.val + (p - dotMod p d x.val y.val % p)) +
          p * dotMod p d y.val x.val := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        have hpdef : p = h + h + 1 := by dsimp only [p]; omega
        rw [hpdef]; simp only [Nat.add_mul, Nat.one_mul]; omega
      rw [hrearr, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mul_mod, mod_sub_cancel p _ hp,
          Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    else
      simp only [h2d, ↓reduceIte]
      change basePDigit p prod.val i % p =
             ((basePDigit p (fromBaseP p (2 * d + 1) (fun j =>
                 if j = 2 * d then (basePDigit p x.val (2 * d) + h * dotMod p d x.val x.val) % p
                 else basePDigit p x.val j)) i +
               basePDigit p (fromBaseP p (2 * d + 1) (fun j =>
                 if j = 2 * d then (basePDigit p y.val (2 * d) + h * dotMod p d y.val y.val) % p
                 else basePDigit p y.val j)) i) % p) % p
      rw [basePDigit_fromBaseP p hp (2 * d + 1) _ i (by omega),
          basePDigit_fromBaseP p hp (2 * d + 1) _ i (by omega)]
      simp only [h2d, ↓reduceIte, Nat.mod_mod]
      rw [hprod_dig i (by omega), Nat.mod_mod, mod_add_left_mod, mod_add_right_mod]

/-- **All-`k` Hypergraph Isomorphism `H_k(p_+^{1+2d}) ≅ H_k((Z/pZ)^{2d+1})`:**
    Combines Theorem 1 (Baer) + Theorem 2 (Quadratic Shear) for EVERY odd `p = 2h+1 ≥ 3`,
    EVERY `d ≥ 1`, and EVERY `k : Nat`! -/
theorem oddHeis_hasKAP_iff_vec (h d k : Nat) (S : Fin ((2 * h + 1) ^ (2 * d + 1)) → Bool) :
    HasKAP k (oddHeisGroup (2 * h + 1) d (by omega)) S ↔
    HasKAP k (vecModGroup (2 * h + 1) (2 * d + 1) (by omega))
      (fun y => S ((oddHeis_baer_iso_vec h d).invFun y)) := by
  rw [baer_hasKAP_iff_all_k _ _ (oddHeis_isClass2 (2 * h + 1) d (by omega)) (oddHeis_halving h d)]
  exact iso_hasKAP_iff (oddHeis_baer_iso_vec h d) k S

/-! ## Section 3. Exponent-9 Extraspecial `3_-^{1+2}` Baer Isomorphism & Order-27 Witnesses -/

/-- Exponent-9 extraspecial group `3_-^{1+2} = ⟨a, b | a^9 = b^3 = 1, b a b⁻¹ = a^4⟩` on `Fin 27`,
    encoded as `3 * i + j` (`i ∈ [0..8]`, `j ∈ [0..2]`). -/
def pow4Mod9 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | _ => 7

private theorem pow4Mod9_mul (j l : Nat) (hj : j < 3) (hl : l < 3) :
    (pow4Mod9 j * pow4Mod9 l) % 9 = pow4Mod9 ((j + l) % 3) := by
  have h1 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have h2 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide

private theorem pow4Mod9_eq (j : Nat) (hj : j < 3) : pow4Mod9 j = 1 + 3 * j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

def extraspecial3Minus : FinGroup 27 where
  mul u v :=
    let i := u.val / 3; let j := u.val % 3
    let k := v.val / 3; let l := v.val % 3
    ⟨3 * ((i + k * pow4Mod9 j) % 9) + (j + l) % 3, by omega⟩
  one := ⟨0, by decide⟩
  inv u :=
    let i := u.val / 3; let j := u.val % 3
    let nj := (3 - j) % 3
    ⟨3 * (((9 - i % 9) * pow4Mod9 nj) % 9) + nj, by omega⟩
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    have ha : a.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hb : b.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hc : c.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hdivL : (3 * ((a.val / 3 + b.val / 3 * pow4Mod9 (a.val % 3)) % 9) + (a.val % 3 + b.val % 3) % 3) / 3 =
                 (a.val / 3 + b.val / 3 * pow4Mod9 (a.val % 3)) % 9 := by omega
    have hmodL : (3 * ((a.val / 3 + b.val / 3 * pow4Mod9 (a.val % 3)) % 9) + (a.val % 3 + b.val % 3) % 3) % 3 =
                 (a.val % 3 + b.val % 3) % 3 := by omega
    have hdivR : (3 * ((b.val / 3 + c.val / 3 * pow4Mod9 (b.val % 3)) % 9) + (b.val % 3 + c.val % 3) % 3) / 3 =
                 (b.val / 3 + c.val / 3 * pow4Mod9 (b.val % 3)) % 9 := by omega
    have hmodR : (3 * ((b.val / 3 + c.val / 3 * pow4Mod9 (b.val % 3)) % 9) + (b.val % 3 + c.val % 3) % 3) % 3 =
                 (b.val % 3 + c.val % 3) % 3 := by omega
    rw [hdivL, hmodL, hdivR, hmodR]
    have hmod3 : ((a.val % 3 + b.val % 3) % 3 + c.val % 3) % 3 = (a.val % 3 + (b.val % 3 + c.val % 3) % 3) % 3 := by
      rw [mod_add_left_mod, mod_add_right_mod 3 (a.val % 3), Nat.add_assoc]
    rw [hmod3]
    congr 1; congr 1
    rw [mod_add_left_mod, ← mod_add_right_mod 9 _ (c.val / 3 * pow4Mod9 ((a.val % 3 + b.val % 3) % 3)),
        ← pow4Mod9_mul (a.val % 3) (b.val % 3) ha hb, Nat.mul_mod (c.val / 3), Nat.mod_mod,
        ← Nat.mul_mod, mod_add_right_mod]
    rw [← mod_add_right_mod 9 (a.val / 3), Nat.mul_mod _ (pow4Mod9 (a.val % 3)), Nat.mod_mod,
        ← Nat.mul_mod, mod_add_right_mod, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm (pow4Mod9 (b.val % 3)) (pow4Mod9 (a.val % 3)), Nat.add_assoc]
  one_mul a := by
    apply Fin.ext; dsimp only
    have h0 : pow4Mod9 (0 % 3) = 1 := rfl
    rw [h0]; omega
  mul_one a := by
    apply Fin.ext; dsimp only; omega
  inv_mul a := by
    apply Fin.ext; dsimp only
    have ha : a.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hnj : (3 - a.val % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hdiv : (3 * (((9 - a.val / 3 % 9) * pow4Mod9 ((3 - a.val % 3) % 3)) % 9) + (3 - a.val % 3) % 3) / 3 =
                ((9 - a.val / 3 % 9) * pow4Mod9 ((3 - a.val % 3) % 3)) % 9 := by omega
    have hmod : (3 * (((9 - a.val / 3 % 9) * pow4Mod9 ((3 - a.val % 3) % 3)) % 9) + (3 - a.val % 3) % 3) % 3 =
                (3 - a.val % 3) % 3 := by omega
    rw [hdiv, hmod]
    have hj0 : ((3 - a.val % 3) % 3 + a.val % 3) % 3 = 0 := by omega
    rw [hj0, mod_add_left_mod, ← Nat.add_mul]
    have hi0 : ((9 - a.val / 3 % 9) + a.val / 3) % 9 = 0 := by
      rw [Nat.add_comm]; exact mod_sub_cancel 9 (a.val / 3) (by decide)
    rw [Nat.mul_mod, hi0, Nat.zero_mul, Nat.zero_mod]
  mul_inv a := by
    apply Fin.ext; dsimp only
    have ha : a.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hnj : (3 - a.val % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hdiv : (3 * (((9 - a.val / 3 % 9) * pow4Mod9 ((3 - a.val % 3) % 3)) % 9) + (3 - a.val % 3) % 3) / 3 =
                ((9 - a.val / 3 % 9) * pow4Mod9 ((3 - a.val % 3) % 3)) % 9 := by omega
    have hmod : (3 * (((9 - a.val / 3 % 9) * pow4Mod9 ((3 - a.val % 3) % 3)) % 9) + (3 - a.val % 3) % 3) % 3 =
                (3 - a.val % 3) % 3 := by omega
    rw [hdiv, hmod]
    have hj0 : (a.val % 3 + (3 - a.val % 3) % 3) % 3 = 0 := by omega
    rw [hj0, ← mod_add_right_mod 9 (a.val / 3), Nat.mul_mod _ (pow4Mod9 (a.val % 3)), Nat.mod_mod,
        ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (9 - a.val / 3 % 9),
        pow4Mod9_mul _ _ hnj ha, mod_add_left_mod]
    have hj0' : (3 - a.val % 3 + a.val % 3) % 3 = 0 := by omega
    rw [hj0', pow4Mod9, Nat.mul_one, Nat.mod_mod, mod_add_right_mod]
    rw [mod_sub_cancel 9 (a.val / 3) (by decide)]

/-- Abelian group `Z_9 × Z_3` on `Fin 27` (`3 * i + j`). -/
def abelZ9xZ3 : FinGroup 27 where
  mul u v :=
    let i := u.val / 3; let j := u.val % 3
    let k := v.val / 3; let l := v.val % 3
    ⟨3 * ((i + k) % 9) + (j + l) % 3, by omega⟩
  one := ⟨0, by decide⟩
  inv u :=
    let i := u.val / 3; let j := u.val % 3
    ⟨3 * ((9 - i % 9) % 9) + (3 - j) % 3, by omega⟩
  mul_assoc a b c := by apply Fin.ext; dsimp only; omega
  one_mul a := by apply Fin.ext; dsimp only; omega
  mul_one a := by apply Fin.ext; dsimp only; omega
  inv_mul a := by apply Fin.ext; dsimp only; omega
  mul_inv a := by apply Fin.ext; dsimp only; omega

theorem extraspecial3Minus_nonabelian :
    extraspecial3Minus.mul ⟨3, by decide⟩ ⟨1, by decide⟩ ≠
    extraspecial3Minus.mul ⟨1, by decide⟩ ⟨3, by decide⟩ := by decide

/-- Exact commutator formula in `3_-^{1+2}`: `[x, y] = (3*(x_j * y_i - y_j * x_i) mod 9, 0)` (purely central!). -/
private theorem extraspecial3Minus_comm_central_form (x y : Fin 27) :
    (gcomm extraspecial3Minus x y).val % 3 = 0 ∧ (gcomm extraspecial3Minus x y).val / 3 % 3 = 0 := by
  revert x y; decide

private theorem extraspecial3Minus_cent_of_div3 (z : Fin 27) (h1 : z.val % 3 = 0) (h2 : z.val / 3 % 3 = 0) :
    IsCentral extraspecial3Minus z := by
  intro w
  apply Fin.ext; dsimp only [extraspecial3Minus]
  rw [h1]
  have hpw : pow4Mod9 0 = 1 := rfl
  rw [hpw, Nat.mul_one, Nat.zero_add, Nat.add_zero]
  have hwm : w.val % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [pow4Mod9_eq (w.val % 3) hwm]
  have hz3 : 3 ∣ z.val / 3 := Nat.dvd_of_mod_eq_zero h2
  rcases hz3 with ⟨q, hq⟩
  rw [hq]
  have hmod9 : (w.val / 3 + 3 * q * (1 + 3 * (w.val % 3))) % 9 = (3 * q + w.val / 3) % 9 := by
    have hm : 3 * q * (3 * (w.val % 3)) = 9 * (q * (w.val % 3)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm q 3 (w.val % 3), ← Nat.mul_assoc]
    have : w.val / 3 + 3 * q * (1 + 3 * (w.val % 3)) = (3 * q + w.val / 3) + 9 * (q * (w.val % 3)) := by
      rw [Nat.mul_add, Nat.mul_one, hm]; omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [hmod9]

theorem extraspecial3Minus_isClass2 : IsClass2 extraspecial3Minus := fun x y =>
  let ⟨h1, h2⟩ := extraspecial3Minus_comm_central_form x y
  extraspecial3Minus_cent_of_div3 _ h1 h2

theorem extraspecial3Minus_halving :
    HasCentralHalving extraspecial3Minus (fun z => gpow extraspecial3Minus z 2) :=
  odd_central_exponent_halving extraspecial3Minus 1 (by
    intro z hz
    have h1 := hz ⟨1, by decide⟩
    have h3 := hz ⟨3, by decide⟩
    clear hz
    revert z h1 h3; decide)

/-- Explicit group isomorphism `baerGroup extraspecial3Minus ≅ abelZ9xZ3`:
    `(i, j) ↦ (i + 3 * i * j mod 9, j)`! -/
def iso3MinusBaerToZ9xZ3 :
    FinGroupIso
      (baerGroup extraspecial3Minus (fun z => gpow extraspecial3Minus z 2)
        extraspecial3Minus_isClass2 extraspecial3Minus_halving)
      abelZ9xZ3 where
  toFun u :=
    let i := u.val / 3; let j := u.val % 3
    ⟨3 * ((i + 3 * i * j) % 9) + j, by omega⟩
  invFun v :=
    let i := v.val / 3; let j := v.val % 3
    ⟨3 * ((i + 6 * i * j) % 9) + j, by omega⟩
  left_inv := by decide
  right_inv := by decide
  map_mul := by decide

/-- **MAIN THEOREM 3 — Exact All-`k` Hypergraph Isomorphism `H_k(3_-^{1+2}) ≅ H_k(Z_9 × Z_3)`:**
    Every `k`-AP (`k ≥ 3`) in the exponent-9 non-abelian extraspecial group `3_-^{1+2}` maps
    bijectively onto a `k`-AP of `Z_9 × Z_3`! -/
theorem extraspecial3Minus_hasKAP_iff_Z9xZ3 (k : Nat) (S : Fin 27 → Bool) :
    HasKAP k extraspecial3Minus S ↔
    HasKAP k abelZ9xZ3 (fun y => S (iso3MinusBaerToZ9xZ3.invFun y)) := by
  rw [baer_hasKAP_iff_all_k _ _ extraspecial3Minus_isClass2 extraspecial3Minus_halving]
  exact iso_hasKAP_iff iso3MinusBaerToZ9xZ3 k S

/-! ## Section 4. Sharp `p = 2` Contrast: Exact All-`(d, r)` Arf–Witt Product Law & Cross-Slice Rigidity -/

/-- Exact order `2^r * n` matching `iterZ2Prod`. -/
def z2PowOrder : Nat → Nat → Nat
  | 0, n => n
  | r + 1, n => 2 * z2PowOrder r n

theorem z2PowOrder_eq (r n : Nat) : z2PowOrder r n = 2 ^ r * n := by
  induction r with
  | zero => simp [z2PowOrder]
  | succ k ih =>
    simp only [z2PowOrder, ih, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- Iterated direct product `Z_2^r × G` of order `2^r * n`. -/
def iterZ2Prod {n : Nat} : (r : Nat) → FinGroup n → FinGroup (z2PowOrder r n)
  | 0, G => G
  | r + 1, G => z2Prod (iterZ2Prod r G)

private theorem esCocycle_lt_two_local (d : Nat) (neg : Bool) (u v : Nat) :
    esCocycle d neg u v < 2 := by
  unfold esCocycle
  dsimp only
  have hbp : ∀ k x, bitParity k x < 2 := by
    intro k
    induction k with
    | zero => intro _; simp [bitParity]
    | succ m ih =>
      intro x
      simp only [bitParity]
      have hbit : (x &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
      exact Nat.xor_lt_two_pow (n := 1) (ih (x / 2)) hbit
  have hs := hbp d ((u >>> 1) &&& (v >>> (d + 1)))
  cases neg with
  | false => exact hs
  | true =>
    have ha : ((u >>> 1) &&& 1) &&& ((v >>> 1) &&& 1) < 2 := by
      have hle := Nat.and_le_left (n := (u >>> 1) &&& 1) (m := (v >>> 1) &&& 1)
      have hlt : (u >>> 1) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
      omega
    have hb : ((u >>> (d + 1)) &&& 1) &&& ((v >>> (d + 1)) &&& 1) < 2 := by
      have hle := Nat.and_le_left (n := (u >>> (d + 1)) &&& 1) (m := (v >>> (d + 1)) &&& 1)
      have hlt : (u >>> (d + 1)) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
      omega
    exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) hs ha) hb

private theorem esCocycle_ignore_lsb (d : Nat) (neg : Bool) (u v : Nat) :
    esCocycle d neg u v = esCocycle d neg (2 * (u / 2)) (2 * (v / 2)) := by
  unfold esCocycle
  have hu1 : u >>> 1 = (2 * (u / 2)) >>> 1 := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  have hv1 : v >>> 1 = (2 * (v / 2)) >>> 1 := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  have hud : u >>> (d + 1) = (2 * (u / 2)) >>> (d + 1) := by
    simp only [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
  have hvd : v >>> (d + 1) = (2 * (v / 2)) >>> (d + 1) := by
    simp only [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
  rw [hu1, hv1, hud, hvd]

private theorem esCocycle_zero_left_local (d : Nat) (neg : Bool) (v : Nat) :
    esCocycle d neg 0 v = 0 := by
  unfold esCocycle
  have hbp0 : ∀ k, bitParity k 0 = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => simp [bitParity, ih]
  cases neg <;> simp [hbp0]

private theorem esCocycle_zero_right_local (d : Nat) (neg : Bool) (u : Nat) :
    esCocycle d neg u 0 = 0 := by
  unfold esCocycle
  have hbp0 : ∀ k, bitParity k 0 = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => simp [bitParity, ih]
  cases neg <;> simp [hbp0]

/-- Every extraspecial 2-group `E_d^±` has exponent 4, hence `NoOrder3` (`g^3 = 1 ⇒ g = 1`). -/
theorem extraspecial_noOrder3 (d : Nat) (neg : Bool) :
    (extraspecialGroup d neg).NoOrder3 := by
  intro g hg3
  let G := extraspecialGroup d neg
  have hg4 : G.mul (G.mul (G.mul g g) g) g = G.one := by
    rw [G.mul_assoc (G.mul g g) g g]
    apply Fin.ext
    rw [extraspecial_sq_val]
    have hsq := extraspecial_sq_val d neg g
    have hlt := esCocycle_lt_two_local d neg g.val g.val
    rw [esCocycle_ignore_lsb]
    have hdiv0 : (G.mul g g).val / 2 = 0 := by rw [hsq]; omega
    rw [hdiv0, Nat.mul_zero, esCocycle_zero_left_local]
    rfl
  rw [hg3, G.one_mul] at hg4
  exact hg4

/-- **MAIN THEOREM 4A — Exact All-`(d, r)` Arf–Witt Product Law (`Z_2^r × E_d^±`):**
    For EVERY `d ≥ 1` and EVERY `r : Nat`:
    - `α_4(Z_2^r × E_d^+) = 2^r * (2^{2d} + 2^d)`
    - `α_4(Z_2^r × E_d^-) = 2^r * (2^{2d} + 2^{d - 1})` -/
theorem extraspecialPlus_z2r_ap4_exact (d r : Nat) (hd : 1 ≤ d) :
    (iterZ2Prod r (extraspecialPlus d)).ExactMax (2 ^ r * (2 ^ (2 * d) + 2 ^ d)) := by
  have hno3 : ∀ k, (iterZ2Prod k (extraspecialPlus d)).NoOrder3 := by
    intro k
    induction k with
    | zero => exact extraspecial_noOrder3 d false
    | succ j ih => exact z2Prod_noOrder3 _ ih
  induction r with
  | zero =>
    change (extraspecialPlus d).ExactMax (1 * (2 ^ (2 * d) + 2 ^ d))
    rw [Nat.one_mul]
    exact extraspecialPlus_ap4_exact d hd
  | succ k ih =>
    have hdbl := z2_doubling (iterZ2Prod k (extraspecialPlus d)) (hno3 k) ih
    have heq : 2 * (2 ^ k * (2 ^ (2 * d) + 2 ^ d)) = 2 ^ (k + 1) * (2 ^ (2 * d) + 2 ^ d) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rwa [heq] at hdbl

theorem extraspecialMinus_z2r_ap4_exact (d r : Nat) (hd : 1 ≤ d) :
    (iterZ2Prod r (extraspecialMinus d)).ExactMax (2 ^ r * (2 ^ (2 * d) + 2 ^ (d - 1))) := by
  have hno3 : ∀ k, (iterZ2Prod k (extraspecialMinus d)).NoOrder3 := by
    intro k
    induction k with
    | zero => exact extraspecial_noOrder3 d true
    | succ j ih => exact z2Prod_noOrder3 _ ih
  induction r with
  | zero =>
    change (extraspecialMinus d).ExactMax (1 * (2 ^ (2 * d) + 2 ^ (d - 1)))
    rw [Nat.one_mul]
    exact extraspecialMinus_ap4_exact d hd
  | succ k ih =>
    have hdbl := z2_doubling (iterZ2Prod k (extraspecialMinus d)) (hno3 k) ih
    have heq : 2 * (2 ^ k * (2 ^ (2 * d) + 2 ^ (d - 1))) = 2 ^ (k + 1) * (2 ^ (2 * d) + 2 ^ (d - 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rwa [heq] at hdbl

/-- Exact Arf–Witt splitting across the entire 2-parameter family `Z_2^r × E_d^±`:
    `α_4(Z_2^r × E_d^+) - α_4(Z_2^r × E_d^-) = 2^{r + d - 1}` for all `d ≥ 1, r ≥ 0`. -/
theorem extraspecial_z2r_arf_witt_splitting (d r : Nat) (hd : 1 ≤ d) :
    2 ^ r * (2 ^ (2 * d) + 2 ^ d) - 2 ^ r * (2 ^ (2 * d) + 2 ^ (d - 1)) = 2 ^ (r + d - 1) := by
  have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m => simp only [Nat.pow_succ, Nat.add_sub_cancel]; omega
  have hdiff : (2 ^ (2 * d) + 2 ^ d) - (2 ^ (2 * d) + 2 ^ (d - 1)) = 2 ^ (d - 1) := by
    rw [hpow]
    have : 2 ^ (2 * d) + (2 ^ (d - 1) + 2 ^ (d - 1)) = (2 ^ (2 * d) + 2 ^ (d - 1)) + 2 ^ (d - 1) := by
      omega
    rw [this, Nat.add_sub_cancel_left]
  rw [← Nat.mul_sub, hdiff, ← Nat.pow_add]
  have : r + (d - 1) = r + d - 1 := by omega
  rw [this]

private theorem two_mul_xor_eq (x y : Nat) : (2 * x) ^^^ (2 * y) = 2 * (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, Nat.mul_mod_right]; decide
  | succ j =>
    simp only [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2), Nat.testBit_xor]

private theorem two_mul_add_bit_eq_xor (x b : Nat) (hb : b < 2) : (2 * x) ^^^ b = 2 * x + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  have hb0 : b = 0 ∨ b = 1 := by omega
  rcases hb0 with rfl | rfl
  · simp
  · cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have h1 : (2 * x) % 2 = 0 := by omega
      have h2 : (2 * x + 1) % 2 = 1 := by omega
      rw [h1, h2]; decide
    | succ j =>
      simp only [Nat.testBit_succ]
      have h1 : (1 : Nat) / 2 = 0 := rfl
      have h2 : (2 * x + 1) / 2 = x := by omega
      have h3 : (2 * x) / 2 = x := by omega
      rw [h1, h2, h3, Nat.zero_testBit, Bool.xor_false]

/-- **MAIN THEOREM 4B — Cross-Slice Global Isotropic Core Rigidity:**
    In ANY 4-AP-free subset `S ⊆ Z_2 × E_d^±`, even doubled cosets `u` in slice `b1` and `w`
    in the OPPOSITE slice `b2` must be mutually singular (`esQ d neg (u ^^^ w) = 0`)! -/
theorem extraspecial_z2Prod_cross_slice_singular (d : Nat) (neg : Bool)
    (S : Fin (2 * 2 ^ (2 * d + 1)) → Bool)
    (hfree : (z2Prod (extraspecialGroup d neg)).AP4Free S)
    (b1 b2 : Bool) (u w : Nat) (hu : u < 2 ^ (2 * d)) (hw : w < 2 ^ (2 * d))
    (hu0 : S (encZ2 b1 ⟨2 * u, by rw [Nat.pow_succ]; omega⟩) = true)
    (hu1 : S (encZ2 b1 ⟨2 * u + 1, by rw [Nat.pow_succ]; omega⟩) = true)
    (hw0 : S (encZ2 b2 ⟨2 * w, by rw [Nat.pow_succ]; omega⟩) = true)
    (hw1 : S (encZ2 b2 ⟨2 * w + 1, by rw [Nat.pow_succ]; omega⟩) = true) :
    esQ d neg (u ^^^ w) = 0 := by
  have hpow : 2 ^ (2 * d + 1) = 2 * 2 ^ (2 * d) := by rw [Nat.pow_succ, Nat.mul_comm]
  let G := extraspecialGroup d neg
  let G2 := z2Prod G
  let s := u ^^^ w
  have hs_lt : s < 2 ^ (2 * d) := Nat.xor_lt_two_pow hu hw
  cases hq : esQ d neg s with
  | zero => rfl
  | succ k =>
    exfalso
    have hq1 : esQ d neg s = 1 := by
      have hlt := esQ_lt_two d neg s; omega
    have hu_ne_w : u ≠ w := by
      intro heq; subst heq
      dsimp only [s] at hq1
      rw [Nat.xor_self, esQ_zero d neg] at hq1; omega
    let xu0 : Fin (2 ^ (2 * d + 1)) := ⟨2 * u, by omega⟩
    let xu1 : Fin (2 ^ (2 * d + 1)) := ⟨2 * u + 1, by omega⟩
    let h : Fin (2 ^ (2 * d + 1)) := ⟨2 * s, by omega⟩
    let f := esCocycle d neg (2 * u) (2 * s)
    have hf_lt : f < 2 := esCocycle_lt_two_local d neg (2 * u) (2 * s)
    let xw_f : Fin (2 ^ (2 * d + 1)) := ⟨2 * w + f, by omega⟩
    let xw_nf : Fin (2 ^ (2 * d + 1)) := ⟨2 * w + (f ^^^ 1), by
      have : f ^^^ 1 < 2 := Nat.xor_lt_two_pow (n := 1) hf_lt (by decide)
      omega⟩
    have hh2 : G.mul h h = ⟨1, by omega⟩ := by
      apply Fin.ext
      rw [extraspecial_sq_val]
      exact hq1
    have hmul_z : ∀ x : Fin (2 ^ (2 * d + 1)), (G.mul x ⟨1, by omega⟩).val = x.val ^^^ 1 := by
      intro x
      change (x.val ^^^ 1) ^^^ esCocycle d neg x.val 1 = x.val ^^^ 1
      rw [esCocycle_ignore_lsb, show 2 * (1 / 2) = 0 from rfl, esCocycle_zero_right_local, Nat.xor_zero]
    have hxuh : G.mul xu0 h = xw_f := by
      apply Fin.ext
      change ((2 * u) ^^^ (2 * s)) ^^^ f = 2 * w + f
      rw [two_mul_xor_eq]
      have huw : u ^^^ s = w := by
        dsimp only [s]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [huw, two_mul_add_bit_eq_xor w f hf_lt]
    have ht2_G : G.mul (G.mul xu0 h) h = xu1 := by
      rw [G.mul_assoc, hh2]
      apply Fin.ext
      rw [hmul_z xu0]
      exact two_mul_add_bit_eq_xor u 1 (by decide)
    have ht3_G : G.mul (G.mul (G.mul xu0 h) h) h = xw_nf := by
      rw [G.mul_assoc (G.mul xu0 h) h h, hh2, hxuh]
      apply Fin.ext
      rw [hmul_z xw_f]
      dsimp only [xw_f, xw_nf]
      rw [← two_mul_add_bit_eq_xor w f hf_lt, Nat.xor_assoc,
          two_mul_add_bit_eq_xor w (f ^^^ 1) (Nat.xor_lt_two_pow (n := 1) hf_lt (by decide))]
    let a : Fin (2 * 2 ^ (2 * d + 1)) := encZ2 b1 xu0
    let g : Fin (2 * 2 ^ (2 * d + 1)) := encZ2 (xor b1 b2) h
    have ht1 : G2.mul a g = encZ2 b2 xw_f := by
      dsimp only [G2, z2Prod, a, g]
      rw [decBit_encZ2, decBit_encZ2, decElem_encZ2, decElem_encZ2, hxuh]
      have hx : xor b1 (xor b1 b2) = b2 := by cases b1 <;> cases b2 <;> rfl
      rw [hx]
    have ht2 : G2.mul (G2.mul a g) g = encZ2 b1 xu1 := by
      rw [ht1]
      dsimp only [G2, z2Prod, g]
      rw [decBit_encZ2, decBit_encZ2, decElem_encZ2, decElem_encZ2, ← hxuh, ht2_G]
      have hx : xor b2 (xor b1 b2) = b1 := by cases b1 <;> cases b2 <;> rfl
      rw [hx]
    have ht3 : G2.mul (G2.mul (G2.mul a g) g) g = encZ2 b2 xw_nf := by
      rw [ht2]
      dsimp only [G2, z2Prod, g]
      rw [decBit_encZ2, decBit_encZ2, decElem_encZ2, decElem_encZ2, ← ht2_G, ht3_G]
      have hx : xor b1 (xor b1 b2) = b2 := by cases b1 <;> cases b2 <;> rfl
      rw [hx]
    have hm_wf : S (encZ2 b2 xw_f) = true := by
      have hf01 : f = 0 ∨ f = 1 := by omega
      rcases hf01 with hf0 | hf1
      · have heq : xw_f = ⟨2 * w, by omega⟩ := Fin.ext (by dsimp only [xw_f]; omega)
        rw [heq]; exact hw0
      · have heq : xw_f = ⟨2 * w + 1, by omega⟩ := Fin.ext (by dsimp only [xw_f]; omega)
        rw [heq]; exact hw1
    have hm_wnf : S (encZ2 b2 xw_nf) = true := by
      have hf01 : f = 0 ∨ f = 1 := by omega
      rcases hf01 with hf0 | hf1
      · have h01 : (0 : Nat) ^^^ 1 = 1 := rfl
        have heq : xw_nf = ⟨2 * w + 1, by omega⟩ := Fin.ext (by dsimp only [xw_nf]; rw [hf0, h01])
        rw [heq]; exact hw1
      · have h11 : (1 : Nat) ^^^ 1 = 0 := rfl
        have heq : xw_nf = ⟨2 * w, by omega⟩ := Fin.ext (by dsimp only [xw_nf]; rw [hf1, h11]; omega)
        rw [heq]; exact hw0
    have hnf_ne : f ≠ f ^^^ 1 := by
      have hf01 : f = 0 ∨ f = 1 := by omega
      rcases hf01 with hf0 | hf1
      · rw [hf0]; decide
      · rw [hf1]; decide
    have hnf_lt : f ^^^ 1 < 2 := Nat.xor_lt_two_pow (n := 1) hf_lt (by decide)
    apply hfree
    refine ⟨a, g, hu0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht1]; exact hm_wf
    · rw [ht2]; exact hu1
    · rw [ht3]; exact hm_wnf
    · rw [ht1]; intro heq; have h2 := congrArg Fin.val (encZ2_inj heq).2; dsimp only [xu0, xw_f] at h2; omega
    · rw [ht2]; intro heq; have h2 := congrArg Fin.val (encZ2_inj heq).2; dsimp only [xu0, xu1] at h2; omega
    · rw [ht3]; intro heq; have h2 := congrArg Fin.val (encZ2_inj heq).2; dsimp only [xu0, xw_nf] at h2; omega
    · rw [ht2, ht1]; intro heq; have h2 := congrArg Fin.val (encZ2_inj heq).2; dsimp only [xw_f, xu1] at h2; omega
    · rw [ht3, ht1]; intro heq; have h2 := congrArg Fin.val (encZ2_inj heq).2; dsimp only [xw_f, xw_nf] at h2; omega
    · rw [ht3, ht2]; intro heq; have h2 := congrArg Fin.val (encZ2_inj heq).2; dsimp only [xu1, xw_nf] at h2; omega

end BaerNilpotentAndArfProduct
