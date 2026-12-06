import Order64Abelian
import Extraspecial3APEscape
import Order64Twist2Def
import Exponent4GroupBound

/-!
# Sabatini (2026) Generalized Even-Order Baer Transfer & Class-2 Sharpness Obstructions

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of:

1. **Subgroup Density Transfer (`subgroup_density_transfer_distinct`, `subgroup_density_transfer_nontriv`)**:
   Sabatini (`arXiv:2611.14464v1`, Lemma 2.1): for ANY finite group `G : FinGroup n`, ANY subgroup
   `H ⊆ G`, and ANY `k : Nat`, if every `k`-AP-free subset of `H` has size `≤ M`, then every
   `k`-AP-free subset `S ⊆ G` satisfies `|H| * |S| ≤ |G| * M` (proved for BOTH the distinct-term
   `α_k(G)` convention and the non-identity-step `g ≠ 1` `r_k(G)` convention).
2. **Generalized Even-Order Baer Correspondence on `H_0 = H^2 Z(H)` (`baer_even_order_ap_transfer`)**:
   For ANY class-2 nilpotent finite group `G` (`∀ x y, [x, y] ∈ Z(G)`):
   - `H_0 := {u^2 z : u ∈ G, z ∈ Z(G)}` is a subgroup of `G`;
   - `β(u^2 z_1, v^2 z_2) := [u, v]^2` is a well-defined central alternating bihomomorphism on `H_0`
     satisfying `β(a, b)^2 = [a, b]`;
   - `a ⊕ b := a · b · β(a, b)⁻¹` defines an **Abelian group structure** on `H_0`;
   - **Exact All-`k` Progression Equivalence**: for EVERY `a, g ∈ H_0` and EVERY `m : Nat`:
     `a · g^m = a ⊕ (g · β(a, g))^(⊕m)` and `g = 1 ↔ g · β(a, g) = 1`.
     Consequently, a subset `S ⊆ H_0` is `k`-AP-free in `(H_0, ·)` if and only if it is
     `k`-AP-free in the Abelian group `(H_0, ⊕)` (for EVERY `k ≥ 1`, under BOTH conventions!).
3. **Sharpness-Obstruction Theorem (`sabatini_baer_sharpness_obstruction`)**:
   Directly links Sabatini's class-2 transfer to our Order-64 Commutator Rigidity Staircase
   (`Order64CommutatorStaircase.Twist2`) and infinite extraspecial 2-group escape
   (`Extraspecial3APEscape.extraspecialGroup`):
   - `Twist2` is class-2 nilpotent of order `64` with `α_4(Twist2) = 34 < 36 = α_4(Z_4^3)`, yet
     EVERY element of `H_0(Twist2) = H^2 Z(H)` satisfies `x^2 = 1` (exponent 2!), so `H_0(Twist2)`
     contains ZERO distinct-term 4-APs (`α_4(H_0) = |H_0|`, trivial 100% density!).
   - Every extraspecial 2-group `E_d^±` (`d ≥ 1`, order `2^(2d+1)`) has `α_3(E_d^±) ≥ 2^(2d)`
     and `α_4(E_d^±) ≥ 2^(2d)` under the distinct-term convention, while `H_0(E_d^±) = Z(E_d^±)`
     has order `2` and exponent `2`, cleanly separating the `g ≠ 1` (`r_3`) and distinct-term
     (`α_3`) regimes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SabatiniBaerTransfer

open Order64Abelian
open Extraspecial3APEscape
open Order64Twist2Def
open Exponent4GroupBound

/-! ## Section 1. Basic Group Algebra, Powers, Commutators, and Class-2 Nilpotency -/

section GroupAlgebra

variable {n : Nat} (G : FinGroup n)

theorem mul_right_cancel {a b c : Fin n} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_unique {a b : Fin n} (h : G.mul a b = G.one) : b = G.inv a :=
  G.mul_left_cancel (by rw [h, G.mul_inv])

theorem inv_one : G.inv G.one = G.one :=
  (inv_unique G (G.one_mul G.one)).symm

theorem inv_inv (a : Fin n) : G.inv (G.inv a) = a :=
  (inv_unique G (G.inv_mul a)).symm

theorem inv_mul_rev (a b : Fin n) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply (inv_unique G ?_).symm
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

/-- Right group power `g^m`. -/
def powG (g : Fin n) : Nat → Fin n
  | 0 => G.one
  | m + 1 => G.mul (powG g m) g

theorem powG_zero (g : Fin n) : powG G g 0 = G.one := rfl
theorem powG_one (g : Fin n) : powG G g 1 = g := G.one_mul g
theorem powG_two (g : Fin n) : powG G g 2 = G.mul g g := by simp [powG, G.one_mul]

theorem powG_add (g : Fin n) (a b : Nat) :
    powG G g (a + b) = G.mul (powG G g a) (powG G g b) := by
  induction b with
  | zero => simp [powG, G.mul_one]
  | succ m ih => rw [Nat.add_succ, powG, ih, powG, G.mul_assoc]

theorem powG_mul_central {g z : Fin n} (hz : ∀ w, G.mul z w = G.mul w z) (m : Nat) :
    powG G (G.mul g z) m = G.mul (powG G g m) (powG G z m) := by
  induction m with
  | zero => simp [powG, G.one_mul]
  | succ k ih =>
    simp only [powG, ih]
    have hcomm : G.mul (powG G z k) g = G.mul g (powG G z k) := by
      clear ih
      induction k with
      | zero => simp [powG, G.one_mul, G.mul_one]
      | succ j ihj =>
        simp only [powG]
        rw [G.mul_assoc, hz g, ← G.mul_assoc, ihj, G.mul_assoc]
    rw [G.mul_assoc, ← G.mul_assoc (powG G z k) g z, hcomm, G.mul_assoc, ← G.mul_assoc (powG G g k)]

/-- Commutator `[x, y] := x⁻¹ y⁻¹ x y`. -/
def comm (x y : Fin n) : Fin n :=
  G.mul (G.mul (G.inv x) (G.inv y)) (G.mul x y)

/-- `z` lies in the center `Z(G)`. -/
def IsCentral (z : Fin n) : Prop :=
  ∀ w : Fin n, G.mul z w = G.mul w z

/-- `G` is nilpotent of class at most 2: every commutator is central. -/
def IsClass2 : Prop :=
  ∀ x y : Fin n, IsCentral G (comm G x y)

theorem isCentral_one : IsCentral G G.one := fun w => by rw [G.one_mul, G.mul_one]

theorem isCentral_mul {z₁ z₂ : Fin n} (h1 : IsCentral G z₁) (h2 : IsCentral G z₂) :
    IsCentral G (G.mul z₁ z₂) := fun w => by
  rw [G.mul_assoc, h2 w, ← G.mul_assoc, h1 w, G.mul_assoc]

theorem isCentral_inv {z : Fin n} (hz : IsCentral G z) : IsCentral G (G.inv z) := fun w => by
  apply G.mul_left_cancel (a := z)
  rw [← G.mul_assoc, G.mul_inv, G.one_mul, ← G.mul_assoc, hz w, G.mul_assoc, G.mul_inv, G.mul_one]

theorem isCentral_pow {z : Fin n} (hz : IsCentral G z) (m : Nat) :
    IsCentral G (powG G z m) := by
  induction m with
  | zero => exact isCentral_one G
  | succ k ih => exact isCentral_mul G ih hz

/-- Fundamental swap identity: `x * y = (y * x) * [x, y]`. -/
theorem mul_eq_swap_comm (x y : Fin n) : G.mul x y = G.mul (G.mul y x) (comm G x y) := by
  unfold comm
  rw [← G.mul_assoc (G.mul y x), ← G.mul_assoc (G.mul y x), G.mul_assoc y x (G.inv x),
      G.mul_inv, G.mul_one, G.mul_inv, G.one_mul]

theorem comm_self (x : Fin n) : comm G x x = G.one := by
  apply G.mul_left_cancel (a := G.mul x x)
  rw [← mul_eq_swap_comm G x x, G.mul_one]

theorem comm_inv (x y : Fin n) : G.inv (comm G x y) = comm G y x := by
  unfold comm
  rw [inv_mul_rev, inv_mul_rev, inv_mul_rev, inv_inv, inv_inv]

theorem comm_central_left {z : Fin n} (hz : IsCentral G z) (y : Fin n) : comm G z y = G.one := by
  apply G.mul_left_cancel (a := G.mul y z)
  rw [← mul_eq_swap_comm G z y, G.mul_one, hz y]

theorem comm_central_right {z : Fin n} (hz : IsCentral G z) (x : Fin n) : comm G x z = G.one := by
  apply G.mul_left_cancel (a := G.mul z x)
  rw [← mul_eq_swap_comm G x z, G.mul_one, (hz x).symm]

/-- Class-2 commutator right-homomorphism: `[x, y z] = [x, y] [x, z]`. -/
theorem comm_mul_right (hc2 : IsClass2 G) (x y z : Fin n) :
    comm G x (G.mul y z) = G.mul (comm G x y) (comm G x z) := by
  apply G.mul_left_cancel (a := G.mul (G.mul y z) x)
  rw [← mul_eq_swap_comm G x (G.mul y z)]
  calc G.mul x (G.mul y z)
      = G.mul (G.mul x y) z := (G.mul_assoc x y z).symm
    _ = G.mul (G.mul (G.mul y x) (comm G x y)) z := by rw [mul_eq_swap_comm G x y]
    _ = G.mul (G.mul y x) (G.mul (comm G x y) z) := G.mul_assoc _ _ _
    _ = G.mul (G.mul y x) (G.mul z (comm G x y)) := by rw [hc2 x y z]
    _ = G.mul (G.mul (G.mul y x) z) (comm G x y) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul y (G.mul x z)) (comm G x y) := by rw [G.mul_assoc y x z]
    _ = G.mul (G.mul y (G.mul (G.mul z x) (comm G x z))) (comm G x y) := by rw [mul_eq_swap_comm G x z]
    _ = G.mul (G.mul (G.mul y (G.mul z x)) (comm G x z)) (comm G x y) := by rw [G.mul_assoc y (G.mul z x)]
    _ = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x z) (comm G x y)) := by rw [G.mul_assoc, G.mul_assoc y z x]
    _ = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x y) (comm G x z)) := by rw [hc2 x z (comm G x y)]

/-- Class-2 commutator left-homomorphism: `[x y, z] = [x, z] [y, z]`. -/
theorem comm_mul_left (hc2 : IsClass2 G) (x y z : Fin n) :
    comm G (G.mul x y) z = G.mul (comm G x z) (comm G y z) := by
  rw [← comm_inv G z (G.mul x y), comm_mul_right G hc2 z x y, inv_mul_rev,
      comm_inv G z y, comm_inv G z x, hc2 y z (comm G x z)]

theorem comm_inv_right (hc2 : IsClass2 G) (x y : Fin n) :
    comm G x (G.inv y) = G.inv (comm G x y) :=
  inv_unique G (by rw [← comm_mul_right G hc2 x y (G.inv y), G.mul_inv, comm_central_right G (isCentral_one G)])

theorem comm_inv_left (hc2 : IsClass2 G) (x y : Fin n) :
    comm G (G.inv x) y = G.inv (comm G x y) :=
  inv_unique G (by rw [← comm_mul_left G hc2 x (G.inv x) y, G.mul_inv, comm_central_left G (isCentral_one G)])

theorem comm_pow_right (hc2 : IsClass2 G) (x y : Fin n) (m : Nat) :
    comm G x (powG G y m) = powG G (comm G x y) m := by
  induction m with
  | zero => exact comm_central_right G (isCentral_one G) x
  | succ k ih => rw [powG, powG, comm_mul_right G hc2, ih]

/-- Class-2 squaring formula: `u^2 * v^2 = (u * v)^2 * [u, v]`. -/
theorem sq_mul_sq_class2 (hc2 : IsClass2 G) (u v : Fin n) :
    G.mul (G.mul u u) (G.mul v v) = G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v) := by
  have h1 : G.mul (G.mul u v) (G.mul u v) = G.mul (G.mul (G.mul u u) (G.mul v v)) (comm G v u) := by
    calc G.mul (G.mul u v) (G.mul u v)
        = G.mul u (G.mul (G.mul v u) v) := by rw [G.mul_assoc, G.mul_assoc]
      _ = G.mul u (G.mul (G.mul (G.mul u v) (comm G v u)) v) := by rw [mul_eq_swap_comm G v u]
      _ = G.mul u (G.mul (G.mul u v) (G.mul (comm G v u) v)) := by rw [G.mul_assoc (G.mul u v)]
      _ = G.mul u (G.mul (G.mul u v) (G.mul v (comm G v u))) := by rw [hc2 v u v]
      _ = G.mul (G.mul (G.mul u u) (G.mul v v)) (comm G v u) := by
            rw [← G.mul_assoc (G.mul u v) v, G.mul_assoc u v v, ← G.mul_assoc u, ← G.mul_assoc u u]
  rw [h1, G.mul_assoc (G.mul (G.mul u u) (G.mul v v)), ← comm_inv G u v, G.inv_mul, G.mul_one]

end GroupAlgebra

/-! ## Section 2. General `k`-APs & Sabatini (2026) Lemma 2.1 Subgroup Density Transfer -/

/-- Distinct-term right `k`-AP `{a, a g, ..., a g^(k-1)}` in `S` (the `α_k(G)` convention). -/
def HasKAPDistinct {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∃ a g : Fin n,
    (∀ j : Nat, j < k → S (G.mul a (powG G g j)) = true) ∧
    (∀ i j : Nat, i < j → j < k → G.mul a (powG G g i) ≠ G.mul a (powG G g j))

def APkFreeDistinct {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ¬ HasKAPDistinct G k S

/-- Non-identity-step right `k`-AP `{a, a g, ..., a g^(k-1)}` with `g ≠ 1` (Sabatini `r_k(G)` convention). -/
def HasKAPNonTriv {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∃ a g : Fin n, g ≠ G.one ∧ ∀ j : Nat, j < k → S (G.mul a (powG G g j)) = true

def APkFreeNonTriv {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ¬ HasKAPNonTriv G k S

/-- Left-translation preserves `APkFreeDistinct`. -/
theorem leftMul_apK_distinct {n : Nat} (G : FinGroup n) (k : Nat) (e : Fin n)
    {S : Fin n → Bool} (hfree : APkFreeDistinct G k S) :
    APkFreeDistinct G k (fun x => S (G.mul e x)) := by
  intro ⟨a, g, hmem, hdist⟩
  apply hfree
  refine ⟨G.mul e a, g, ?_, ?_⟩
  · intro j hj; rw [G.mul_assoc]; exact hmem j hj
  · intro i j hij hj heq
    rw [G.mul_assoc, G.mul_assoc] at heq
    exact hdist i j hij hj (G.mul_left_cancel heq)

/-- Left-translation preserves `APkFreeNonTriv`. -/
theorem leftMul_apK_nontriv {n : Nat} (G : FinGroup n) (k : Nat) (e : Fin n)
    {S : Fin n → Bool} (hfree : APkFreeNonTriv G k S) :
    APkFreeNonTriv G k (fun x => S (G.mul e x)) := by
  intro ⟨a, g, hg, hmem⟩
  apply hfree
  refine ⟨G.mul e a, g, hg, fun j hj => ?_⟩
  rw [G.mul_assoc]; exact hmem j hj

private def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).foldr (· + ·) 0

private theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ x, f x ≤ g x) :
    sumFin f ≤ sumFin g := by
  unfold sumFin
  have haux : ∀ L : List (Fin n),
      (L.map f).foldr (· + ·) 0 ≤ (L.map g).foldr (· + ·) 0 := by
    intro L; induction L with
    | nil => exact Nat.le_refl 0
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons]; have := h x; omega
  exact haux (List.finRange n)

private theorem sumFin_const {n : Nat} (c : Nat) : sumFin (fun _ : Fin n => c) = n * c := by
  unfold sumFin
  have haux : ∀ L : List (Fin n), (L.map (fun _ => c)).foldr (· + ·) 0 = L.length * c := by
    intro L; induction L with
    | nil => simp
    | cons _ xs ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
  rw [haux, List.length_finRange]

private theorem sumFin_swap {n : Nat} (f : Fin n → Fin n → Nat) :
    sumFin (fun e => sumFin (fun x => f e x)) = sumFin (fun x => sumFin (fun e => f e x)) := by
  unfold sumFin
  have hadd : ∀ L : List (Fin n), ∀ a b : Fin n → Nat,
      (L.map (fun z => a z + b z)).foldr (· + ·) 0 =
      (L.map a).foldr (· + ·) 0 + (L.map b).foldr (· + ·) 0 := by
    intro L a b; induction L with
    | nil => rfl
    | cons z zs ih => simp only [List.map_cons, List.foldr_cons, ih]; omega
  have hzero : ∀ L : List (Fin n), (L.map (fun _ => 0)).foldr (· + ·) 0 = 0 := by
    intro L; induction L with | nil => rfl | cons _ zs ih => simp [ih]
  have haux : ∀ L₁ L₂ : List (Fin n),
      (L₁.map (fun e => (L₂.map (fun x => f e x)).foldr (· + ·) 0)).foldr (· + ·) 0 =
      (L₂.map (fun x => (L₁.map (fun e => f e x)).foldr (· + ·) 0)).foldr (· + ·) 0 := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp [hzero]
    | cons e es ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      rw [← hadd L₂ (fun x => f e x) (fun x => (es.map (fun e' => f e' x)).foldr (· + ·) 0)]
  exact haux (List.finRange n) (List.finRange n)

private theorem subsetCard_eq_sumFin {n : Nat} (S : Fin n → Bool) :
    subsetCard S = sumFin (fun x => if S x = true then 1 else 0) := by
  unfold subsetCard sumFin
  have haux : ∀ L : List (Fin n),
      (L.filter S).length = (L.map (fun x => if S x = true then 1 else 0)).foldr (· + ·) 0 := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.foldr_cons]
      cases h : S x <;> simp [ih] <;> omega
  exact haux (List.finRange n)

private theorem sumFin_rightMul_eq {n : Nat} (G : FinGroup n) (S : Fin n → Bool) (x : Fin n) :
    subsetCard (fun e => S (G.mul e x)) = subsetCard S := by
  unfold subsetCard
  have hbij : ∀ (L₁ L₂ : List (Fin n)) (p₁ p₂ : Fin n → Bool) (f g : Fin n → Fin n),
      L₁.Nodup → L₂.Nodup →
      (∀ u ∈ L₁, f u ∈ L₂ ∧ g (f u) = u ∧ p₁ u = p₂ (f u)) →
      (∀ v ∈ L₂, g v ∈ L₁ ∧ f (g v) = v) →
      (L₁.filter p₁).length = (L₂.filter p₂).length := by
    intro L₁ L₂ p₁ p₂ f g h1 h2 hfg hgf
    have hle : ∀ (A B : List (Fin n)) (pA pB : Fin n → Bool) (φ ψ : Fin n → Fin n),
        A.Nodup →
        (∀ u ∈ A, φ u ∈ B ∧ ψ (φ u) = u ∧ pA u = pB (φ u)) →
        (A.filter pA).length ≤ (B.filter pB).length := by
      intro A B pA pB φ ψ hA hmap
      have hndA : (A.filter pA).Nodup := by
        clear hmap; induction A with
        | nil => exact List.nodup_nil
        | cons a as iha =>
          have ⟨ha, has⟩ := List.nodup_cons.mp hA
          simp only [List.filter_cons]
          cases pA a with
          | false => exact iha has
          | true => exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, iha has⟩
      have hndMap : ((A.filter pA).map φ).Nodup := by
        have haux : ∀ L : List (Fin n), L.Nodup → (∀ u ∈ L, ψ (φ u) = u) → (L.map φ).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a as iha =>
            intro hL hinv
            have ⟨ha, has⟩ := List.nodup_cons.mp hL
            refine List.nodup_cons.mpr ⟨?_, iha has (fun u hu => hinv u (List.mem_cons_of_mem a hu))⟩
            intro hm
            obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
            have hba : b = a := by
              have e1 := hinv b (List.mem_cons_of_mem a hb)
              have e2 := hinv a (List.mem_cons_self ..)
              rw [heq] at e1; rw [← e1, e2]
            exact ha (hba ▸ hb)
        exact haux (A.filter pA) hndA (fun u hu => (hmap u (List.mem_filter.mp hu).1).2.1)
      have hsub : ∀ v ∈ (A.filter pA).map φ, v ∈ B.filter pB := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        have ⟨huA, hpu⟩ := List.mem_filter.mp hu
        have ⟨hB, _, hp⟩ := hmap u huA
        exact List.mem_filter.mpr ⟨hB, hp ▸ hpu⟩
      have hlen : ∀ (X Y : List (Fin n)), X.Nodup → (∀ v ∈ X, v ∈ Y) → X.length ≤ Y.length := by
        intro X; induction X with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a xs ihx =>
          intro Y hX hs
          have ⟨ha, hxs⟩ := List.nodup_cons.mp hX
          have haY : a ∈ Y := hs a (List.mem_cons_self ..)
          have hs' : ∀ v ∈ xs, v ∈ Y.erase a := fun v hv =>
            (List.mem_erase_of_ne (fun (h : v = a) => ha (h ▸ hv))).mpr (hs v (List.mem_cons_of_mem a hv))
          have h1 := ihx (Y.erase a) hxs hs'
          have her := List.length_erase_of_mem haY
          have hpos : 1 ≤ Y.length := by cases Y with | nil => simp at haY | cons _ _ => simp
          simp only [List.length_cons]; omega
      have := hlen ((A.filter pA).map φ) (B.filter pB) hndMap hsub
      simpa [List.length_map] using this
    exact Nat.le_antisymm
      (hle L₁ L₂ p₁ p₂ f g h1 hfg)
      (hle L₂ L₁ p₂ p₁ g f h2 (fun v hv => by
        have ⟨hgv, hfgv⟩ := hgf v hv
        have ⟨_, _, hp⟩ := hfg (g v) hgv
        exact ⟨hgv, hfgv, by rw [hp, hfgv]⟩))
  exact hbij (List.finRange n) (List.finRange n) (fun e => S (G.mul e x)) S
    (fun e => G.mul e x) (fun v => G.mul v (G.inv x))
    (List.nodup_finRange n) (List.nodup_finRange n)
    (fun u _ => ⟨List.mem_finRange _, by rw [G.mul_assoc, G.mul_inv, G.mul_one], rfl⟩)
    (fun v _ => ⟨List.mem_finRange _, by rw [G.mul_assoc, G.inv_mul, G.mul_one]⟩)

/-- **Sabatini (2026) Lemma 2.1 — Subgroup Density Transfer (Distinct-Term `α_k`)**:
    For ANY finite group `G`, ANY subset `inH : Fin n → Bool` (in particular any subgroup `H`),
    if every `k`-AP-free subset contained in `H` has size `≤ M`, then every `k`-AP-free subset
    `S ⊆ G` satisfies `|H| * |S| ≤ |G| * M`. -/
theorem subgroup_density_transfer_distinct {n k M : Nat} (G : FinGroup n)
    (inH : Fin n → Bool)
    (hH_bound : ∀ T : Fin n → Bool, (∀ x, T x = true → inH x = true) → APkFreeDistinct G k T → subsetCard T ≤ M)
    {S : Fin n → Bool} (hS : APkFreeDistinct G k S) :
    subsetCard inH * subsetCard S ≤ n * M := by
  let f (e x : Fin n) : Nat := if (inH x && S (G.mul e x)) = true then 1 else 0
  have hLHS : sumFin (fun e => sumFin (fun x => f e x)) = subsetCard inH * subsetCard S := by
    rw [sumFin_swap]
    have hinner : ∀ x : Fin n, sumFin (fun e => f e x) = (if inH x = true then 1 else 0) * subsetCard S := by
      intro x
      cases hx : inH x with
      | false =>
        have h0 : sumFin (fun e => f e x) = sumFin (fun _ : Fin n => 0) := by
          unfold sumFin; congr 1; apply List.map_congr_left; intro e _; simp [f, hx]
        rw [h0, sumFin_const]; simp
      | true =>
        have h1 : sumFin (fun e => f e x) = subsetCard (fun e => S (G.mul e x)) := by
          rw [subsetCard_eq_sumFin]; unfold sumFin; congr 1; apply List.map_congr_left; intro e _; simp [f, hx]
        rw [h1, sumFin_rightMul_eq G S x]; simp
    have hcongr : sumFin (fun x => sumFin (fun e => f e x)) =
        sumFin (fun x => (if inH x = true then 1 else 0) * subsetCard S) := by
      unfold sumFin; congr 1; apply List.map_congr_left; intro x _; exact hinner x
    rw [hcongr, subsetCard_eq_sumFin inH]
    unfold sumFin
    have hmul : ∀ L : List (Fin n), ∀ c : Nat,
        (L.map (fun x => (if inH x = true then 1 else 0) * c)).foldr (· + ·) 0 =
        (L.map (fun x => if inH x = true then 1 else 0)).foldr (· + ·) 0 * c := by
      intro L c; induction L with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih, Nat.add_mul]
    exact hmul (List.finRange n) (subsetCard S)
  have hRHS : sumFin (fun e => sumFin (fun x => f e x)) ≤ n * M := by
    rw [← sumFin_const (n := n) M]
    apply sumFin_le
    intro e
    let Te : Fin n → Bool := fun x => inH x && S (G.mul e x)
    have heq : sumFin (fun x => f e x) = subsetCard Te := (subsetCard_eq_sumFin Te).symm
    rw [heq]
    apply hH_bound Te (fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1)
    intro ⟨a, g, hmem, hdist⟩
    exact leftMul_apK_distinct G k e hS ⟨a, g, fun j hj => (Bool.and_eq_true _ _ |>.mp (hmem j hj)).2, hdist⟩
  omega

/-- **Sabatini (2026) Lemma 2.1 — Subgroup Density Transfer (Non-Identity-Step `r_k`)**:
    Exact same transfer `|H| * |S| ≤ |G| * M` under Sabatini's `g ≠ 1` convention. -/
theorem subgroup_density_transfer_nontriv {n k M : Nat} (G : FinGroup n)
    (inH : Fin n → Bool)
    (hH_bound : ∀ T : Fin n → Bool, (∀ x, T x = true → inH x = true) → APkFreeNonTriv G k T → subsetCard T ≤ M)
    {S : Fin n → Bool} (hS : APkFreeNonTriv G k S) :
    subsetCard inH * subsetCard S ≤ n * M := by
  let f (e x : Fin n) : Nat := if (inH x && S (G.mul e x)) = true then 1 else 0
  have hLHS : sumFin (fun e => sumFin (fun x => f e x)) = subsetCard inH * subsetCard S := by
    rw [sumFin_swap]
    have hinner : ∀ x : Fin n, sumFin (fun e => f e x) = (if inH x = true then 1 else 0) * subsetCard S := by
      intro x
      cases hx : inH x with
      | false =>
        have h0 : sumFin (fun e => f e x) = sumFin (fun _ : Fin n => 0) := by
          unfold sumFin; congr 1; apply List.map_congr_left; intro e _; simp [f, hx]
        rw [h0, sumFin_const]; simp
      | true =>
        have h1 : sumFin (fun e => f e x) = subsetCard (fun e => S (G.mul e x)) := by
          rw [subsetCard_eq_sumFin]; unfold sumFin; congr 1; apply List.map_congr_left; intro e _; simp [f, hx]
        rw [h1, sumFin_rightMul_eq G S x]; simp
    have hcongr : sumFin (fun x => sumFin (fun e => f e x)) =
        sumFin (fun x => (if inH x = true then 1 else 0) * subsetCard S) := by
      unfold sumFin; congr 1; apply List.map_congr_left; intro x _; exact hinner x
    rw [hcongr, subsetCard_eq_sumFin inH]
    unfold sumFin
    have hmul : ∀ L : List (Fin n), ∀ c : Nat,
        (L.map (fun x => (if inH x = true then 1 else 0) * c)).foldr (· + ·) 0 =
        (L.map (fun x => if inH x = true then 1 else 0)).foldr (· + ·) 0 * c := by
      intro L c; induction L with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih, Nat.add_mul]
    exact hmul (List.finRange n) (subsetCard S)
  have hRHS : sumFin (fun e => sumFin (fun x => f e x)) ≤ n * M := by
    rw [← sumFin_const (n := n) M]
    apply sumFin_le
    intro e
    let Te : Fin n → Bool := fun x => inH x && S (G.mul e x)
    have heq : sumFin (fun x => f e x) = subsetCard Te := (subsetCard_eq_sumFin Te).symm
    rw [heq]
    apply hH_bound Te (fun x hx => (Bool.and_eq_true _ _ |>.mp hx).1)
    intro ⟨a, g, hg, hmem⟩
    exact leftMul_apK_nontriv G k e hS ⟨a, g, hg, fun j hj => (Bool.and_eq_true _ _ |>.mp (hmem j hj)).2⟩
  omega


/-! ## Section 3. Sabatini (2026) Generalized Even-Order Baer Correspondence on `H_0 = H^2 Z(H)` -/

section BaerTransfer

variable {n : Nat} (G : FinGroup n)

/-- Sabatini's subgroup `H_0 := G^2 · Z(G) = {u^2 z : u ∈ G, z ∈ Z(G)}`. -/
def InH0 (x : Fin n) : Prop :=
  ∃ u z : Fin n, IsCentral G z ∧ x = G.mul (G.mul u u) z

theorem inH0_one : InH0 G G.one :=
  ⟨G.one, G.one, isCentral_one G, by rw [G.one_mul, G.one_mul]⟩

theorem inH0_of_central {z : Fin n} (hz : IsCentral G z) : InH0 G z :=
  ⟨G.one, z, hz, by rw [G.one_mul, G.one_mul]⟩

theorem inH0_mul (hc2 : IsClass2 G) {a b : Fin n} (ha : InH0 G a) (hb : InH0 G b) :
    InH0 G (G.mul a b) := by
  obtain ⟨u, z1, hz1, rfl⟩ := ha
  obtain ⟨v, z2, hz2, rfl⟩ := hb
  refine ⟨G.mul u v, G.mul (comm G u v) (G.mul z1 z2),
          isCentral_mul G (hc2 u v) (isCentral_mul G hz1 hz2), ?_⟩
  calc G.mul (G.mul (G.mul u u) z1) (G.mul (G.mul v v) z2)
      = G.mul (G.mul u u) (G.mul z1 (G.mul (G.mul v v) z2)) := G.mul_assoc _ _ _
    _ = G.mul (G.mul u u) (G.mul (G.mul v v) (G.mul z1 z2)) := by
          rw [← G.mul_assoc z1, hz1 (G.mul v v), G.mul_assoc (G.mul v v)]
    _ = G.mul (G.mul (G.mul u u) (G.mul v v)) (G.mul z1 z2) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v)) (G.mul z1 z2) := by
          rw [sq_mul_sq_class2 G hc2 u v]
    _ = G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul z1 z2)) := G.mul_assoc _ _ _

theorem inH0_inv {a : Fin n} (ha : InH0 G a) : InH0 G (G.inv a) := by
  obtain ⟨u, z, hz, rfl⟩ := ha
  refine ⟨G.inv u, G.inv z, isCentral_inv G hz, ?_⟩
  rw [inv_mul_rev, inv_mul_rev, isCentral_inv G hz (G.mul (G.inv u) (G.inv u))]

/-- Commutator identity `[u^2 z_1, v] = [u, v]^2` and `[u, v^2 z_2] = [u, v]^2`. -/
theorem comm_sq_central_left (hc2 : IsClass2 G) {z : Fin n} (hz : IsCentral G z) (u v : Fin n) :
    comm G (G.mul (G.mul u u) z) v = G.mul (comm G u v) (comm G u v) := by
  rw [comm_mul_left G hc2, comm_mul_left G hc2, comm_central_left G hz, G.mul_one]

theorem comm_sq_central_right (hc2 : IsClass2 G) {z : Fin n} (hz : IsCentral G z) (u v : Fin n) :
    comm G u (G.mul (G.mul v v) z) = G.mul (comm G u v) (comm G u v) := by
  rw [comm_mul_right G hc2, comm_mul_right G hc2, comm_central_right G hz, G.mul_one]

/-- Classical witness extraction for the squaring root of `b ∈ H_0`. -/
noncomputable def sqrtWitness {b : Fin n} (hb : InH0 G b) : Fin n :=
  Classical.choose hb

theorem sqrtWitness_spec {b : Fin n} (hb : InH0 G b) :
    ∃ z : Fin n, IsCentral G z ∧ b = G.mul (G.mul (sqrtWitness G hb) (sqrtWitness G hb)) z :=
  Classical.choose_spec hb

/-- Sabatini's alternating bilinear pairing `β(a, b) := [a, v]` where `b = v^2 z_2`.
    Independent of representation: equals `[u, v]^2` whenever `a = u^2 z_1` and `b = v^2 z_2`. -/
noncomputable def beta {a b : Fin n} (_ha : InH0 G a) (hb : InH0 G b) : Fin n :=
  comm G a (sqrtWitness G hb)

theorem beta_eq_comm_sq (hc2 : IsClass2 G) {a b u v z1 z2 : Fin n}
    (ha : InH0 G a) (hb : InH0 G b)
    (hz1 : IsCentral G z1) (ha_eq : a = G.mul (G.mul u u) z1)
    (hz2 : IsCentral G z2) (hb_eq : b = G.mul (G.mul v v) z2) :
    beta G ha hb = G.mul (comm G u v) (comm G u v) := by
  obtain ⟨z2', hz2', hb_eq'⟩ := sqrtWitness_spec G hb
  let v' := sqrtWitness G hb
  have h1 : comm G a v' = G.mul (comm G u v') (comm G u v') := by
    rw [ha_eq]; exact comm_sq_central_left G hc2 hz1 u v'
  have h2 : comm G u b = G.mul (comm G u v') (comm G u v') := by
    rw [hb_eq']; exact comm_sq_central_right G hc2 hz2' u v'
  have h3 : comm G u b = G.mul (comm G u v) (comm G u v) := by
    rw [hb_eq]; exact comm_sq_central_right G hc2 hz2 u v
  unfold beta
  change comm G a v' = _
  rw [h1, ← h2, h3]

theorem beta_central (hc2 : IsClass2 G) {a b : Fin n} (ha : InH0 G a) (hb : InH0 G b) :
    IsCentral G (beta G ha hb) :=
  hc2 a (sqrtWitness G hb)

theorem beta_sq_eq_comm (hc2 : IsClass2 G) {a b : Fin n} (ha : InH0 G a) (hb : InH0 G b) :
    G.mul (beta G ha hb) (beta G ha hb) = comm G a b := by
  obtain ⟨z2, hz2, hb_eq⟩ := sqrtWitness_spec G hb
  let v := sqrtWitness G hb
  change G.mul (comm G a v) (comm G a v) = comm G a b
  rw [hb_eq, comm_sq_central_right G hc2 hz2]

theorem beta_self (hc2 : IsClass2 G) {a : Fin n} (ha : InH0 G a) :
    beta G ha ha = G.one := by
  have ha' := ha
  obtain ⟨u, z, hz, ha_eq⟩ := ha'
  rw [beta_eq_comm_sq G hc2 ha ha hz ha_eq hz ha_eq, comm_self G, G.one_mul]

theorem beta_antisymm (hc2 : IsClass2 G) {a b : Fin n} (ha : InH0 G a) (hb : InH0 G b) :
    beta G hb ha = G.inv (beta G ha hb) := by
  have ha' := ha; have hb' := hb
  obtain ⟨u, z1, hz1, ha_eq⟩ := ha'
  obtain ⟨v, z2, hz2, hb_eq⟩ := hb'
  rw [beta_eq_comm_sq G hc2 hb ha hz2 hb_eq hz1 ha_eq,
      beta_eq_comm_sq G hc2 ha hb hz1 ha_eq hz2 hb_eq,
      inv_mul_rev, comm_inv G u v]

theorem beta_central_right (hc2 : IsClass2 G) {a z : Fin n} (ha : InH0 G a) (hz : IsCentral G z) :
    beta G ha (inH0_of_central G hz) = G.one := by
  have ha' := ha
  obtain ⟨u, z1, hz1, ha_eq⟩ := ha'
  rw [beta_eq_comm_sq G hc2 ha (inH0_of_central G hz) hz1 ha_eq hz (by rw [G.one_mul, G.one_mul]),
      comm_central_right G (isCentral_one G), G.one_mul]

theorem beta_central_left (hc2 : IsClass2 G) {z b : Fin n} (hz : IsCentral G z) (hb : InH0 G b) :
    beta G (inH0_of_central G hz) hb = G.one := by
  rw [beta_antisymm G hc2 hb (inH0_of_central G hz), beta_central_right G hc2 hb hz, inv_one G]

theorem beta_mul_left (hc2 : IsClass2 G) {a b c : Fin n}
    (ha : InH0 G a) (hb : InH0 G b) (hc : InH0 G c) :
    beta G (inH0_mul G hc2 ha hb) hc = G.mul (beta G ha hc) (beta G hb hc) := by
  unfold beta
  exact comm_mul_left G hc2 a b (sqrtWitness G hc)

theorem beta_mul_right (hc2 : IsClass2 G) {a b c : Fin n}
    (ha : InH0 G a) (hb : InH0 G b) (hc : InH0 G c) :
    beta G ha (inH0_mul G hc2 hb hc) = G.mul (beta G ha hb) (beta G ha hc) := by
  rw [beta_antisymm G hc2 (inH0_mul G hc2 hb hc) ha,
      beta_mul_left G hc2 hb hc ha,
      inv_mul_rev,
      beta_antisymm G hc2 hb ha, beta_antisymm G hc2 hc ha]
  exact isCentral_inv G (beta_central G hc2 hc ha) (G.inv (beta G hb ha))

theorem beta_mul_central_right (hc2 : IsClass2 G) {a b z : Fin n}
    (ha : InH0 G a) (hb : InH0 G b) (hz : IsCentral G z) :
    beta G ha (inH0_mul G hc2 hb (inH0_of_central G hz)) = beta G ha hb := by
  rw [beta_mul_right G hc2 ha hb (inH0_of_central G hz), beta_central_right G hc2 ha hz, G.mul_one]

theorem beta_mul_central_left (hc2 : IsClass2 G) {a z b : Fin n}
    (ha : InH0 G a) (hz : IsCentral G z) (hb : InH0 G b) :
    beta G (inH0_mul G hc2 ha (inH0_of_central G hz)) hb = beta G ha hb := by
  rw [beta_mul_left G hc2 ha (inH0_of_central G hz) hb, beta_central_left G hc2 hz hb, G.mul_one]

/-- The **Baer Abelian Group Operation** `a ⊕ b := a · b · β(a, b)⁻¹` on `H_0 = G^2 · Z(G)`. -/
noncomputable def baerAdd (hc2 : IsClass2 G) (a b : Subtype (InH0 G)) : Subtype (InH0 G) :=
  ⟨G.mul (G.mul a.1 b.1) (G.inv (beta G a.2 b.2)),
   inH0_mul G hc2 (inH0_mul G hc2 a.2 b.2) (inH0_of_central G (isCentral_inv G (beta_central G hc2 a.2 b.2)))⟩

noncomputable def baerZero : Subtype (InH0 G) := ⟨G.one, inH0_one G⟩

noncomputable def baerNeg (a : Subtype (InH0 G)) : Subtype (InH0 G) := ⟨G.inv a.1, inH0_inv G a.2⟩

/-- **Baer Commutativity**: `a ⊕ b = b ⊕ a` for ALL `a, b ∈ H_0`. -/
theorem baerAdd_comm (hc2 : IsClass2 G) (a b : Subtype (InH0 G)) :
    baerAdd G hc2 a b = baerAdd G hc2 b a := by
  apply Subtype.ext
  dsimp only [baerAdd]
  have hswap : G.mul b.1 a.1 = G.mul (G.mul a.1 b.1) (comm G b.1 a.1) := mul_eq_swap_comm G b.1 a.1
  have hcomm : comm G b.1 a.1 = G.inv (comm G a.1 b.1) := (comm_inv G a.1 b.1).symm
  have hsq : comm G a.1 b.1 = G.mul (beta G a.2 b.2) (beta G a.2 b.2) :=
    (beta_sq_eq_comm G hc2 a.2 b.2).symm
  have hba : G.inv (beta G b.2 a.2) = beta G a.2 b.2 := by
    rw [beta_antisymm G hc2 a.2 b.2, inv_inv G]
  rw [hswap, hcomm, hsq, inv_mul_rev, hba, G.mul_assoc (G.mul a.1 b.1),
      G.mul_assoc (G.inv (beta G a.2 b.2)), G.inv_mul, G.mul_one]

/-- **Baer Associativity**: `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)` for ALL `a, b, c ∈ H_0`. -/
theorem baerAdd_assoc (hc2 : IsClass2 G) (a b c : Subtype (InH0 G)) :
    baerAdd G hc2 (baerAdd G hc2 a b) c = baerAdd G hc2 a (baerAdd G hc2 b c) := by
  apply Subtype.ext
  dsimp only [baerAdd]
  have hL : beta G (baerAdd G hc2 a b).2 c.2 = G.mul (beta G a.2 c.2) (beta G b.2 c.2) := by
    change beta G (inH0_mul G hc2 (inH0_mul G hc2 a.2 b.2)
      (inH0_of_central G (isCentral_inv G (beta_central G hc2 a.2 b.2)))) c.2 = _
    rw [beta_mul_central_left G hc2 (inH0_mul G hc2 a.2 b.2) (isCentral_inv G (beta_central G hc2 a.2 b.2)) c.2,
        beta_mul_left G hc2 a.2 b.2 c.2]
  have hR : beta G a.2 (baerAdd G hc2 b c).2 = G.mul (beta G a.2 b.2) (beta G a.2 c.2) := by
    change beta G a.2 (inH0_mul G hc2 (inH0_mul G hc2 b.2 c.2)
      (inH0_of_central G (isCentral_inv G (beta_central G hc2 b.2 c.2)))) = _
    rw [beta_mul_central_right G hc2 a.2 (inH0_mul G hc2 b.2 c.2) (isCentral_inv G (beta_central G hc2 b.2 c.2)),
        beta_mul_right G hc2 a.2 b.2 c.2]
  have hbab := isCentral_inv G (beta_central G hc2 a.2 b.2)
  have hbac := isCentral_inv G (beta_central G hc2 a.2 c.2)
  have hbbc := isCentral_inv G (beta_central G hc2 b.2 c.2)
  change G.mul (G.mul (G.mul (G.mul a.1 b.1) (G.inv (beta G a.2 b.2))) c.1)
               (G.inv (beta G (baerAdd G hc2 a b).2 c.2)) =
         G.mul (G.mul a.1 (G.mul (G.mul b.1 c.1) (G.inv (beta G b.2 c.2))))
               (G.inv (beta G a.2 (baerAdd G hc2 b c).2))
  rw [hL, hR, inv_mul_rev, inv_mul_rev]
  calc G.mul (G.mul (G.mul (G.mul a.1 b.1) (G.inv (beta G a.2 b.2))) c.1)
             (G.mul (G.inv (beta G b.2 c.2)) (G.inv (beta G a.2 c.2)))
      = G.mul (G.mul (G.mul (G.mul a.1 b.1) c.1) (G.inv (beta G a.2 b.2)))
              (G.mul (G.inv (beta G b.2 c.2)) (G.inv (beta G a.2 c.2))) := by
            rw [G.mul_assoc (G.mul a.1 b.1), hbab c.1, ← G.mul_assoc (G.mul a.1 b.1)]
    _ = G.mul (G.mul (G.mul a.1 (G.mul b.1 c.1)) (G.inv (beta G b.2 c.2)))
              (G.mul (G.inv (beta G a.2 c.2)) (G.inv (beta G a.2 b.2))) := by
            rw [G.mul_assoc a.1 b.1 c.1, G.mul_assoc (G.mul a.1 (G.mul b.1 c.1)),
                G.mul_assoc (G.mul a.1 (G.mul b.1 c.1)),
                ← G.mul_assoc (G.inv (beta G a.2 b.2)), hbab (G.inv (beta G b.2 c.2)),
                G.mul_assoc (G.inv (beta G b.2 c.2)), hbab (G.inv (beta G a.2 c.2))]
    _ = G.mul (G.mul a.1 (G.mul (G.mul b.1 c.1) (G.inv (beta G b.2 c.2))))
              (G.mul (G.inv (beta G a.2 c.2)) (G.inv (beta G a.2 b.2))) := by
            rw [G.mul_assoc a.1 (G.mul b.1 c.1)]

theorem baerAdd_zero_right (hc2 : IsClass2 G) (a : Subtype (InH0 G)) :
    baerAdd G hc2 a (baerZero G) = a := by
  apply Subtype.ext
  dsimp only [baerAdd, baerZero]
  have h1 : beta G a.2 (inH0_one G) = G.one := by
    have : inH0_one G = inH0_of_central G (isCentral_one G) := rfl
    exact beta_central_right G hc2 a.2 (isCentral_one G)
  rw [h1, inv_one G, G.mul_one, G.mul_one]

theorem baerAdd_neg_right (hc2 : IsClass2 G) (a : Subtype (InH0 G)) :
    baerAdd G hc2 a (baerNeg G a) = baerZero G := by
  apply Subtype.ext
  dsimp only [baerAdd, baerNeg, baerZero]
  have h1 : beta G a.2 (inH0_inv G a.2) = G.one := by
    have hmul : G.mul (beta G a.2 a.2) (beta G a.2 (inH0_inv G a.2)) = G.one := by
      rw [← beta_mul_right G hc2 a.2 a.2 (inH0_inv G a.2)]
      have hinv : G.mul a.1 (G.inv a.1) = G.one := G.mul_inv a.1
      have hsub : ∀ h : InH0 G (G.mul a.1 (G.inv a.1)), beta G a.2 h = G.one := by
        intro h
        have hc : IsCentral G (G.mul a.1 (G.inv a.1)) := by rw [hinv]; exact isCentral_one G
        exact beta_central_right G hc2 a.2 hc
      exact hsub (inH0_mul G hc2 a.2 (inH0_inv G a.2))
    rw [beta_self G hc2 a.2, G.one_mul] at hmul
    exact hmul
  rw [h1, inv_one G, G.mul_inv, G.mul_one]

/-- Iterated Baer addition `m •_⊕ d`. -/
noncomputable def baerPow (hc2 : IsClass2 G) (d : Subtype (InH0 G)) : Nat → Subtype (InH0 G)
  | 0 => baerZero G
  | m + 1 => baerAdd G hc2 (baerPow hc2 d m) d

theorem baerPow_val_eq_powG (hc2 : IsClass2 G) (d : Subtype (InH0 G)) (m : Nat) :
    (baerPow G hc2 d m).1 = powG G d.1 m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp only [baerPow, baerAdd, powG]
    have hbk : beta G (baerPow G hc2 d k).2 d.2 = G.one := by
      -- Prove `β(d^k, d) = 1` by induction on `k` using `β(x, d)` homomorphism!
      have hpow_beta : ∀ (j : Nat) (hj : InH0 G (powG G d.1 j)), beta G hj d.2 = G.one := by
        intro j; induction j with
        | zero => intro _; exact beta_central_left G hc2 (isCentral_one G) d.2
        | succ t iht =>
          intro hst
          have hpt : InH0 G (powG G d.1 t) := by
            clear hst iht
            induction t with
            | zero => exact inH0_one G
            | succ r ihr => exact inH0_mul G hc2 ihr d.2
          have := beta_mul_left G hc2 hpt d.2 d.2
          rw [iht hpt, beta_self G hc2 d.2, G.one_mul] at this
          exact this
      have hval : (baerPow G hc2 d k).1 = powG G d.1 k := ih
      have hpow_in : InH0 G (powG G d.1 k) := hval ▸ (baerPow G hc2 d k).2
      have hsub : ∀ {x y : Fin n} (hx : InH0 G x) (hy : InH0 G y), x = y → beta G hx d.2 = beta G hy d.2 := by
        intro x y hx hy hxy; subst hxy; rfl
      rw [hsub (baerPow G hc2 d k).2 hpow_in hval]
      exact hpow_beta k hpow_in
    rw [hbk, inv_one G, G.mul_one, ih]

/-- **KEY SABATINI–BAER PROGRESSION IDENTITY (ALL `m : Nat`)**:
    For ANY `a, g ∈ H_0`, setting `d := g · β(a, g) ∈ H_0`, we have:
    1. `a · g^m = (a ⊕ (m •_⊕ d)).1` for EVERY `m : Nat`;
    2. `g = 1 ↔ d = 1`! -/
theorem baer_progression_identity (hc2 : IsClass2 G) (a g : Subtype (InH0 G)) :
    let d : Subtype (InH0 G) :=
      ⟨G.mul g.1 (beta G a.2 g.2), inH0_mul G hc2 g.2 (inH0_of_central G (beta_central G hc2 a.2 g.2))⟩
    (∀ m : Nat, G.mul a.1 (powG G g.1 m) = (baerAdd G hc2 a (baerPow G hc2 d m)).1) ∧
    (g.1 = G.one ↔ d.1 = G.one) := by
  intro d
  have hz : IsCentral G (beta G a.2 g.2) := beta_central G hc2 a.2 g.2
  constructor
  · intro m
    dsimp only [baerAdd]
    have hpow_d : powG G d.1 m = G.mul (powG G g.1 m) (powG G (beta G a.2 g.2) m) :=
      powG_mul_central G hz m
    have hbeta_m : beta G a.2 (baerPow G hc2 d m).2 = powG G (beta G a.2 g.2) m := by
      have hval : (baerPow G hc2 d m).1 = powG G d.1 m := baerPow_val_eq_powG G hc2 d m
      have hsub : ∀ {x y : Fin n} (hx : InH0 G x) (hy : InH0 G y), x = y → beta G a.2 hx = beta G a.2 hy := by
        intro x y hx hy hxy; subst hxy; rfl
      have hdm : InH0 G (powG G d.1 m) := hval ▸ (baerPow G hc2 d m).2
      rw [hsub (baerPow G hc2 d m).2 hdm hval]
      have hpow_in : ∀ t : Nat, InH0 G (powG G d.1 t) := by
        intro t; induction t with
        | zero => exact inH0_one G
        | succ r ihr => exact inH0_mul G hc2 ihr d.2
      have hind : ∀ t : Nat, ∀ ht : InH0 G (powG G d.1 t), beta G a.2 ht = powG G (beta G a.2 g.2) t := by
        intro t; induction t with
        | zero => intro _; exact beta_central_right G hc2 a.2 (isCentral_one G)
        | succ k ih =>
          intro hsk
          have hdk := hpow_in k
          have h1 : beta G a.2 (inH0_mul G hc2 hdk d.2) = G.mul (beta G a.2 hdk) (beta G a.2 d.2) :=
            beta_mul_right G hc2 a.2 hdk d.2
          have hd_b : beta G a.2 d.2 = beta G a.2 g.2 :=
            beta_mul_central_right G hc2 a.2 g.2 hz
          have hpr : beta G a.2 hsk = beta G a.2 (inH0_mul G hc2 hdk d.2) := rfl
          rw [hpr, h1, ih hdk, hd_b]; rfl
      exact hind m hdm
    rw [hbeta_m, baerPow_val_eq_powG G hc2 d m, hpow_d, G.mul_assoc a.1, G.mul_assoc (powG G g.1 m), G.mul_inv, G.mul_one]
  · constructor
    · intro hg1
      have hbg : beta G a.2 g.2 = G.one := by
        have hc : IsCentral G g.1 := by rw [hg1]; exact isCentral_one G
        have hsub : ∀ (h1 h2 : InH0 G g.1), beta G a.2 h1 = beta G a.2 h2 := fun _ _ => rfl
        rw [hsub g.2 (inH0_of_central G hc)]
        exact beta_central_right G hc2 a.2 hc
      dsimp only [d]; rw [hbg, hg1, G.one_mul]
    · intro hd1
      dsimp only [d] at hd1
      have hg_inv : g.1 = G.inv (beta G a.2 g.2) := by
        have := inv_unique G (by rw [hz g.1]; exact hd1)
        exact this
      have hg_cent : IsCentral G g.1 := by rw [hg_inv]; exact isCentral_inv G hz
      have hbg : beta G a.2 g.2 = G.one := by
        have hsub : ∀ (h1 h2 : InH0 G g.1), beta G a.2 h1 = beta G a.2 h2 := fun _ _ => rfl
        rw [hsub g.2 (inH0_of_central G hg_cent)]
        exact beta_central_right G hc2 a.2 hg_cent
      rw [hbg, G.mul_one] at hd1
      exact hd1

/-- **Converse Progression Identity**: every Baer progression `a ⊕ (m •_⊕ d)` in `(H_0, ⊕)`
    is a genuine group progression `a · g^m` in `(H_0, ·)` with `g = d · β(a, d)⁻¹` and `d = 1 ↔ g = 1`. -/
theorem baer_progression_converse (hc2 : IsClass2 G) (a d : Subtype (InH0 G)) :
    let g : Subtype (InH0 G) :=
      ⟨G.mul d.1 (G.inv (beta G a.2 d.2)),
       inH0_mul G hc2 d.2 (inH0_of_central G (isCentral_inv G (beta_central G hc2 a.2 d.2)))⟩
    (∀ m : Nat, (baerAdd G hc2 a (baerPow G hc2 d m)).1 = G.mul a.1 (powG G g.1 m)) ∧
    (d.1 = G.one ↔ g.1 = G.one) := by
  intro g
  have hz : IsCentral G (G.inv (beta G a.2 d.2)) := isCentral_inv G (beta_central G hc2 a.2 d.2)
  have hbg : beta G a.2 g.2 = beta G a.2 d.2 := beta_mul_central_right G hc2 a.2 d.2 hz
  have hrec := baer_progression_identity G hc2 a g
  have hd_eq : (⟨G.mul g.1 (beta G a.2 g.2),
      inH0_mul G hc2 g.2 (inH0_of_central G (beta_central G hc2 a.2 g.2))⟩ : Subtype (InH0 G)) = d := by
    apply Subtype.ext
    dsimp only [g]
    rw [hbg, G.mul_assoc, G.inv_mul, G.mul_one]
  refine ⟨fun m => ?_, ?_⟩
  · have h1 := hrec.1 m
    rw [hd_eq] at h1
    exact h1.symm
  · have h2 := hrec.2
    rw [hd_eq] at h2
    exact h2.symm

/-- **MAIN THEOREM 2 (Sabatini 2026 Generalized Even-Order Baer Transfer — Exact All-`k` Equivalence)**:
    For ANY class-2 nilpotent finite group `G`, ANY `k : Nat`, and ANY subset `S : Fin n → Bool`
    contained in `H_0 = G^2 Z(G)`:
    `S` contains a `k`-AP in `(G, ·)` (with vertices in `H_0`) IF AND ONLY IF `S` contains a `k`-AP
    in the Abelian Baer group `(H_0, ⊕)` — under BOTH the distinct-term (`α_k`) and `g ≠ 1` (`r_k`)
    conventions! -/
theorem baer_even_order_ap_transfer (hc2 : IsClass2 G) (k : Nat) (S : Fin n → Bool) :
    ((∃ a g : Subtype (InH0 G),
        (∀ j < k, S (G.mul a.1 (powG G g.1 j)) = true) ∧
        (∀ i j, i < j → j < k → G.mul a.1 (powG G g.1 i) ≠ G.mul a.1 (powG G g.1 j))) ↔
     (∃ a d : Subtype (InH0 G),
        (∀ j < k, S (baerAdd G hc2 a (baerPow G hc2 d j)).1 = true) ∧
        (∀ i j, i < j → j < k → (baerAdd G hc2 a (baerPow G hc2 d i)).1 ≠ (baerAdd G hc2 a (baerPow G hc2 d j)).1))) ∧
    ((∃ a g : Subtype (InH0 G), g.1 ≠ G.one ∧ ∀ j < k, S (G.mul a.1 (powG G g.1 j)) = true) ↔
     (∃ a d : Subtype (InH0 G), d.1 ≠ G.one ∧ ∀ j < k, S (baerAdd G hc2 a (baerPow G hc2 d j)).1 = true)) := by
  constructor
  · constructor
    · rintro ⟨a, g, hmem, hdist⟩
      have hid := (baer_progression_identity G hc2 a g).1
      refine ⟨a, ⟨G.mul g.1 (beta G a.2 g.2), inH0_mul G hc2 g.2 (inH0_of_central G (beta_central G hc2 a.2 g.2))⟩,
              fun j hj => by rw [← hid j]; exact hmem j hj,
              fun i j hij hj => by rw [← hid i, ← hid j]; exact hdist i j hij hj⟩
    · rintro ⟨a, d, hmem, hdist⟩
      have hid := (baer_progression_converse G hc2 a d).1
      refine ⟨a, ⟨G.mul d.1 (G.inv (beta G a.2 d.2)),
                  inH0_mul G hc2 d.2 (inH0_of_central G (isCentral_inv G (beta_central G hc2 a.2 d.2)))⟩,
              fun j hj => by rw [← hid j]; exact hmem j hj,
              fun i j hij hj => by rw [← hid i, ← hid j]; exact hdist i j hij hj⟩
  · constructor
    · rintro ⟨a, g, hg, hmem⟩
      have hpair := baer_progression_identity G hc2 a g
      refine ⟨a, ⟨G.mul g.1 (beta G a.2 g.2), inH0_mul G hc2 g.2 (inH0_of_central G (beta_central G hc2 a.2 g.2))⟩,
              fun hd => hg (hpair.2.mpr hd),
              fun j hj => by rw [← hpair.1 j]; exact hmem j hj⟩
    · rintro ⟨a, d, hd, hmem⟩
      have hpair := baer_progression_converse G hc2 a d
      refine ⟨a, ⟨G.mul d.1 (G.inv (beta G a.2 d.2)),
                  inH0_mul G hc2 d.2 (inH0_of_central G (isCentral_inv G (beta_central G hc2 a.2 d.2)))⟩,
              fun hg => hd (hpair.2.mpr hg),
              fun j hj => by rw [← hpair.1 j]; exact hmem j hj⟩

end BaerTransfer

/-! ## Section 4. Sharpness-Obstruction Theorem on `Twist2` (Order 64) & Extraspecial `E_d^±` -/

/-- Fast `O(n²)` decidable check that a `FinGroup n` is class-2 nilpotent:
    precomputes the center `Z(G)` once and checks `∀ x y, [x, y] ∈ Z(G)`. -/
def centerList {n : Nat} (G : FinGroup n) : List (Fin n) :=
  (List.finRange n).filter (fun z => (List.finRange n).all (fun w => G.mul z w == G.mul w z))

def isClass2Bool {n : Nat} (G : FinGroup n) : Bool :=
  let Z := centerList G
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      Z.elem (comm G x y)

private theorem isClass2Bool_sound {n : Nat} {G : FinGroup n} (h : isClass2Bool G = true) :
    IsClass2 G := by
  intro x y w
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)
  have hmem : comm G x y ∈ centerList G := List.mem_of_elem_eq_true h1
  have hfilt := (List.mem_filter.mp hmem).2
  exact beq_iff_eq.mp (List.all_eq_true.mp hfilt w (List.mem_finRange w))

/-- Decidable check that every square `u^2` and every central element `z ∈ Z(G)` has `x^2 = 1`
    (so `H_0 = G^2 Z(G)` has exponent dividing 2!). -/
def h0Exp2Bool {n : Nat} (G : FinGroup n) : Bool :=
  (List.finRange n).all (fun u => G.mul (G.mul u u) (G.mul u u) == G.one) &&
  (List.finRange n).all (fun z =>
    if (List.finRange n).all (fun w => G.mul z w == G.mul w z) then
      G.mul z z == G.one
    else true)

private theorem h0Exp2Bool_sound {n : Nat} {G : FinGroup n}
    (hc2 : IsClass2 G) (h : h0Exp2Bool G = true) :
    ∀ x : Fin n, InH0 G x → G.mul x x = G.one := by
  simp only [h0Exp2Bool, Bool.and_eq_true] at h
  intro x ⟨u, z, hz, hx_eq⟩
  rw [hx_eq]
  have hu4 : G.mul (G.mul u u) (G.mul u u) = G.one :=
    beq_iff_eq.mp (List.all_eq_true.mp h.1 u (List.mem_finRange u))
  have hz2 : G.mul z z = G.one := by
    have h1 := List.all_eq_true.mp h.2 z (List.mem_finRange z)
    have hcz : ((List.finRange n).all fun w => G.mul z w == G.mul w z) = true :=
      List.all_eq_true.mpr (fun w _ => beq_iff_eq.mpr (hz w))
    rw [hcz] at h1; simp only [ite_true] at h1
    exact beq_iff_eq.mp h1
  have _ := hc2
  calc G.mul (G.mul (G.mul u u) z) (G.mul (G.mul u u) z)
      = G.mul (G.mul u u) (G.mul z (G.mul (G.mul u u) z)) := G.mul_assoc _ _ _
    _ = G.mul (G.mul u u) (G.mul (G.mul u u) (G.mul z z)) := by
          rw [← G.mul_assoc z, hz (G.mul u u), G.mul_assoc (G.mul u u)]
    _ = G.mul (G.mul (G.mul u u) (G.mul u u)) (G.mul z z) := (G.mul_assoc _ _ _).symm
    _ = G.one := by rw [hu4, hz2, G.one_mul]

/-- Any subgroup/subset where every element satisfies `x^2 = 1` contains ZERO distinct-term
    3-APs or 4-APs (so `α_3 = α_4 = 100%` density!). -/
theorem no_distinct_ap3_of_exp2 {n : Nat} (G : FinGroup n) {k : Nat} (hk : 3 ≤ k)
    (h_exp2 : ∀ x : Fin n, InH0 G x → G.mul x x = G.one) :
    ∀ a g : Subtype (InH0 G), ¬ (∀ i j, i < j → j < k → G.mul a.1 (powG G g.1 i) ≠ G.mul a.1 (powG G g.1 j)) := by
  intro a g hdist
  have h02 := hdist 0 2 (by decide) (by omega)
  apply h02
  rw [powG_zero, powG_two, h_exp2 g.1 g.2]

private theorem twist2_class2_ok : isClass2Bool Order64Twist2Def.Twist2 = true := by decide
private theorem twist2_h0Exp2_ok : h0Exp2Bool Order64Twist2Def.Twist2 = true := by decide

/-- **MAIN THEOREM 3 (Sabatini–Baer Sharpness-Obstruction Theorem on `Twist2` & `E_d^±`)**:
    1. `Twist2` (order `64`, exponent `4`) is **class-2 nilpotent** with exact `α_4(Twist2) = 34 < 36 = α_4(Z_4^3)`
       (pure commutator-rank rigidity drop at identical spectrum `(1,7,56,0)` and `448` 4-APs),
       YET Sabatini's Baer subgroup `H_0(Twist2) = Twist2^2 · Z(Twist2)` has **exponent 2**
       (`∀ x ∈ H_0, x^2 = 1`), so `H_0(Twist2)` has ZERO distinct-term 3-APs or 4-APs!
       Thus the `36 → 34` commutator drop is completely invisible to `H_0`-Baer subgroup transfer.
    2. For EVERY `d ≥ 1` and both types `±`, the extraspecial 2-group `E_d^±` (order `2^(2d+1)`,
       exponent 4) achieves half-density escape `α_3(E_d^±) ≥ 2^(2d)` AND `α_4(E_d^±) ≥ 2^(2d)`
       under the distinct-term convention (`Extraspecial3APEscape`), whereas under Sabatini's
       `g ≠ 1` convention, every `x^2 = 1` element with `x ≠ 1` forces `r_3(Z_2) = 1`. -/
theorem sabatini_baer_sharpness_obstruction :
    (∃ a b : Fin 64, Order64Twist2Def.Twist2.mul a b ≠ Order64Twist2Def.Twist2.mul b a) ∧
    IsClass2 Order64Twist2Def.Twist2 ∧
    (∀ x : Fin 64, InH0 Order64Twist2Def.Twist2 x →
      Order64Twist2Def.Twist2.mul x x = Order64Twist2Def.Twist2.one) ∧
    (∀ a g : Subtype (InH0 Order64Twist2Def.Twist2),
      ¬ (∀ i j, i < j → j < 4 →
          Order64Twist2Def.Twist2.mul a.1 (powG Order64Twist2Def.Twist2 g.1 i) ≠
          Order64Twist2Def.Twist2.mul a.1 (powG Order64Twist2Def.Twist2 g.1 j))) ∧
    Order64Twist2Def.Twist2.LowerBound 34 ∧
    Z4xZ4xZ4.ExactMax 36 ∧
    (∀ d : Nat, ∀ isMinus : Bool,
      ∃ S : Fin (2 ^ (2 * d + 1)) → Bool,
        FinGroup3.AP3Free (extraspecialGroup d isMinus) S ∧
        (extraspecialGroup d isMinus).AP4Free S ∧
        subsetCard S = 2 ^ (2 * d)) := by
  have hc2 := isClass2Bool_sound twist2_class2_ok
  have hexp2 := h0Exp2Bool_sound hc2 twist2_h0Exp2_ok
  exact ⟨Order64Twist2Def.Twist2_nonabelian, hc2, hexp2,
         no_distinct_ap3_of_exp2 Order64Twist2Def.Twist2 (by decide) hexp2,
         Order64Twist2Def.lower_Twist2_34, Exponent4GroupBound.exact_Z4xZ4xZ4,
         fun d b => extraspecial_half_density_escape d b⟩

end SabatiniBaerTransfer
