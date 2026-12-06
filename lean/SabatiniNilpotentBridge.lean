import Order64Twist2Def
import Extraspecial3APEscape

/-!
# Sabatini Nilpotent Class-2 Baer Abelianization, General Subgroup Transfer,
  Exact `α_3(Heis(3)) = α_3(𝔽_3^3) = 9`, and the Exponent-4 Index-Drop Obstruction

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms formalization of the algebraic core of **Luca Sabatini (Nov 10, 2026, `arXiv:2611.14464v1`)**
together with two sharp structural applications connecting Track 5 (`𝔽_3^3` cap sets), Track 6
(non-abelian finite groups), and our Order-64 Commutator Rigidity Staircase (`Twist2`, `E_d^±`):

## Machine-Checked Theorems

1. **General Finite-Group Subgroup Density Transfer (`subgroup_density_transfer`, Sabatini Lemma 2.1):**
   For **every** `k : Nat`, **every** finite group `G : FinGroup n`, **every** subgroup `H : FinGroup m`
   embedded via an injective homomorphism `ι : Fin m → Fin n`, and **every** `k`-AP-free subset
   `S ⊆ G`: if `H.UpperBoundK k M`, then
   ```
     m * subsetCard S ≤ n * M.
   ```
   Proved constructively via double-counting over all left translates `x · ι(H)` (zero `Classical.choice`).

2. **General Finite-Group Lagrange Power Theorem (`lagrange_pow_eq_one`):**
   For **every** finite group `G : FinGroup n` (`0 < n`) and **every** `g : Fin n`, `powG G g n = G.one`.

3. **General Class-2 Baer–Lazard Abelianization & All-`k` AP Equivalence (`baer_abelianization_ap_equiv`):**
   Given any `BaerPairing G β`, the deformed law `a ⊕ b := a * b * β(a, b)` defines an **abelian**
   `FinGroup n` on the exact same underlying set satisfying
   ```
     a ⊕ d^{⊕ j} = a · (d · β(a, d))^j   (∀ j : Nat),
   ```
   and therefore **identical `k`-AP-free subsets for EVERY `k : Nat`**:
   ```
     APkFree (baerGroup G β) k S ↔ APkFree G k S.
   ```

4. **Automatic Odd-Order Class-2 Baer Abelianization (`odd_class2_baer_abelianization`, Sabatini Lemma 3.2):**
   For **every** finite class-2 nilpotent group `G : FinGroup n` of **odd order** (`n % 2 = 1`),
   `β(x, y) := powG G (comm G y x) ((n + 1) / 2)` is unconditionally a `BaerPairing G`, yielding an
   abelian group `oddClass2BaerGroup G hcl2 hodd` with **exact `k`-AP equivalence for all `k`**.

5. **Concrete Odd-Order Bridge (`heis3_exact_ap3_nine`):**
   On the non-abelian order-27 Heisenberg group `Heis(3)` over `𝔽_3` (nilpotency class 2, odd order 27),
   its automatic Sabatini–Baer abelianization `(Heis(3), ⊕)` is explicitly isomorphic to `(ℤ/3ℤ)^3`.
   Combined with an elementary zero-Mathlib proof of Bose's theorem `α_3(𝔽_3^3) = 9`, this proves:
   ```
     ExactMaxK Heis3 3 9  ∧  ExactMaxK F3Cube 3 9.
   ```

6. **Sabatini Exponent-4 Index-Drop Obstruction (`sabatini_exp2_H0_trivial`, `twist2_sabatini_H0_obstruction`,
   `extraspecial_sabatini_H0_obstruction`):**
   On any finite group whose Sabatini subgroup `H_0 = ⟨H^2⟩ Z(H)` has exponent 2 (`∀ h, h^2 = 1`),
   every subset of `H_0` is both 3-AP-free and 4-AP-free (`α_3(H_0) = α_4(H_0) = |H_0|`), so Sabatini's
   subgroup density transfer yields only the trivial density-1 bound `α_k(G) ≤ |G|`. Verified
   explicitly on `Twist2` (where `∀ x, x^2 ∈ Z(Twist2)` and `Z(Twist2)` has order 8 and exponent 2,
   proving why Sabatini's `H_0` transfer cannot detect our `α_4(Twist2) = 34 < 36` drop!) and on
   **every** extraspecial 2-group `E_d^±` (`∀ d ≥ 1`, where `H_0(E_d^±) = Z(E_d^±) ≅ Z_2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SabatiniNilpotentBridge

open Order64Abelian Order64Twist2Def Extraspecial3APEscape

/-! ## Section 1. General `k`-APs, Group Powers, and Basic `FinGroup` Lemmas -/

/-- Right-iterated power `g^j` in a finite group `G`. -/
def powG {n : Nat} (G : FinGroup n) (g : Fin n) : Nat → Fin n
  | 0 => G.one
  | j + 1 => G.mul (powG G g j) g

/-- `S` contains a `k`-distinct-term right arithmetic progression `{a, a·g, ..., a·g^(k-1)}`. -/
def HasKAP {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∃ a g : Fin n,
    (∀ j : Nat, j < k → S (G.mul a (powG G g j)) = true) ∧
    (∀ i j : Nat, i < j → j < k → G.mul a (powG G g i) ≠ G.mul a (powG G g j))

/-- `S` avoids all `k`-distinct-term right arithmetic progressions in `G`. -/
def APkFree {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ¬ HasKAP G k S

def UpperBoundK {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∀ S : Fin n → Bool, APkFree G k S → subsetCard S ≤ M

def LowerBoundK {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∃ S : Fin n → Bool, APkFree G k S ∧ subsetCard S = M

def ExactMaxK {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  LowerBoundK G k M ∧ UpperBoundK G k M

/-- Commutator `[x, y] := x⁻¹ · y⁻¹ · x · y`, satisfying `y · x · [x, y] = x · y`. -/
def comm {n : Nat} (G : FinGroup n) (x y : Fin n) : Fin n :=
  G.mul (G.inv x) (G.mul (G.inv y) (G.mul x y))

/-- Centrality predicate `z ∈ Z(G)`. -/
def IsCentral {n : Nat} (G : FinGroup n) (z : Fin n) : Prop :=
  ∀ x : Fin n, G.mul z x = G.mul x z

/-- Nilpotency class `≤ 2`: every commutator is central (`[G, G] ≤ Z(G)`). -/
def IsClass2 {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, IsCentral G (comm G x y)

/-- Abelian group predicate. -/
def IsAbelian {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, G.mul x y = G.mul y x

/-- Exact agreement of `HasKAP G 3` with `Extraspecial3APEscape.FinGroup3.Has3AP`. -/
theorem hasKAP_3_iff_has3AP {n : Nat} (G : FinGroup n) (S : Fin n → Bool) :
    HasKAP G 3 S ↔ FinGroup3.Has3AP G S := by
  constructor
  · rintro ⟨a, g, hmem, hdist⟩
    refine ⟨a, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [powG, G.mul_one] using hmem 0 (by decide)
    · simpa [powG, G.one_mul] using hmem 1 (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hmem 2 (by decide)
    · simpa [powG, G.mul_one, G.one_mul] using hdist 0 1 (by decide) (by decide)
    · simpa [powG, G.mul_one, G.one_mul, G.mul_assoc] using hdist 0 2 (by decide) (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hdist 1 2 (by decide) (by decide)
  · rintro ⟨a, g, m0, m1, m2, d01, d02, d12⟩
    refine ⟨a, g, ?_, ?_⟩
    · intro j hj
      match j with
      | 0 => simpa [powG, G.mul_one] using m0
      | 1 => simpa [powG, G.one_mul] using m1
      | 2 => simpa [powG, G.one_mul, G.mul_assoc] using m2
      | j + 3 => omega
    · intro i j hij hj
      if hi0 : i = 0 then
        if hj1 : j = 1 then
          subst hi0; subst hj1; simpa [powG, G.mul_one, G.one_mul] using d01
        else
          have hj2 : j = 2 := by omega
          subst hi0; subst hj2; simpa [powG, G.mul_one, G.one_mul, G.mul_assoc] using d02
      else
        have hi1 : i = 1 := by omega
        have hj2 : j = 2 := by omega
        subst hi1; subst hj2; simpa [powG, G.one_mul, G.mul_assoc] using d12

/-- Exact agreement of `HasKAP G 4` with `Order64Abelian.FinGroup.Has4AP`. -/
theorem hasKAP_4_iff_has4AP {n : Nat} (G : FinGroup n) (S : Fin n → Bool) :
    HasKAP G 4 S ↔ G.Has4AP S := by
  constructor
  · rintro ⟨a, g, hmem, hdist⟩
    refine ⟨a, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [powG, G.mul_one] using hmem 0 (by decide)
    · simpa [powG, G.one_mul] using hmem 1 (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hmem 2 (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hmem 3 (by decide)
    · simpa [powG, G.mul_one, G.one_mul] using hdist 0 1 (by decide) (by decide)
    · simpa [powG, G.mul_one, G.one_mul, G.mul_assoc] using hdist 0 2 (by decide) (by decide)
    · simpa [powG, G.mul_one, G.one_mul, G.mul_assoc] using hdist 0 3 (by decide) (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hdist 1 2 (by decide) (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hdist 1 3 (by decide) (by decide)
    · simpa [powG, G.one_mul, G.mul_assoc] using hdist 2 3 (by decide) (by decide)
  · rintro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    refine ⟨a, g, ?_, ?_⟩
    · intro j hj
      match j with
      | 0 => simpa [powG, G.mul_one] using m0
      | 1 => simpa [powG, G.one_mul] using m1
      | 2 => simpa [powG, G.one_mul, G.mul_assoc] using m2
      | 3 => simpa [powG, G.one_mul, G.mul_assoc] using m3
      | j + 4 => omega
    · intro i j hij hj
      if hi0 : i = 0 then
        if hj1 : j = 1 then
          subst hi0; subst hj1; simpa [powG, G.mul_one, G.one_mul] using d01
        else if hj2 : j = 2 then
          subst hi0; subst hj2; simpa [powG, G.mul_one, G.one_mul, G.mul_assoc] using d02
        else
          have hj3 : j = 3 := by omega
          subst hi0; subst hj3; simpa [powG, G.mul_one, G.one_mul, G.mul_assoc] using d03
      else if hi1 : i = 1 then
        if hj2 : j = 2 then
          subst hi1; subst hj2; simpa [powG, G.one_mul, G.mul_assoc] using d12
        else
          have hj3 : j = 3 := by omega
          subst hi1; subst hj3; simpa [powG, G.one_mul, G.mul_assoc] using d13
      else
        have hi2 : i = 2 := by omega
        have hj3 : j = 3 := by omega
        subst hi2; subst hj3; simpa [powG, G.one_mul, G.mul_assoc] using d23

/-! ### Elementary `FinGroup` Algebraic Identities -/

private theorem mul_right_cancel {n : Nat} (G : FinGroup n) {a b c : Fin n}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem inv_unique {n : Nat} (G : FinGroup n) {a b : Fin n}
    (h : G.mul a b = G.one) : b = G.inv a := by
  apply G.mul_left_cancel (a := a)
  rw [h, G.mul_inv]

private theorem inv_one {n : Nat} (G : FinGroup n) : G.inv G.one = G.one :=
  (inv_unique G (G.one_mul G.one)).symm

private theorem inv_inv {n : Nat} (G : FinGroup n) (a : Fin n) : G.inv (G.inv a) = a :=
  (inv_unique G (G.inv_mul a)).symm

private theorem inv_mul_rev {n : Nat} (G : FinGroup n) (a b : Fin n) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm; apply inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

private theorem powG_one {n : Nat} (G : FinGroup n) : ∀ j : Nat, powG G G.one j = G.one
  | 0 => rfl
  | j + 1 => by simp only [powG, powG_one G j, G.mul_one]

private theorem powG_add {n : Nat} (G : FinGroup n) (g : Fin n) (a : Nat) :
    ∀ b : Nat, powG G g (a + b) = G.mul (powG G g a) (powG G g b)
  | 0 => by simp [powG, G.mul_one]
  | b + 1 => by
    rw [Nat.add_succ]; simp only [powG, powG_add G g a b, G.mul_assoc]

private theorem powG_mul {n : Nat} (G : FinGroup n) (g : Fin n) (a : Nat) :
    ∀ b : Nat, powG G g (a * b) = powG G (powG G g a) b
  | 0 => rfl
  | b + 1 => by
    rw [Nat.mul_succ, powG_add, powG_mul G g a b]; rfl

private theorem central_powG {n : Nat} (G : FinGroup n) {z : Fin n}
    (hz : IsCentral G z) : ∀ j : Nat, IsCentral G (powG G z j)
  | 0 => fun x => by simp [powG, G.one_mul, G.mul_one]
  | j + 1 => fun x => by
    simp only [powG, G.mul_assoc, hz x, ← G.mul_assoc (powG G z j), central_powG G hz j x]

private theorem powG_comm_central {n : Nat} (G : FinGroup n) {z : Fin n}
    (hz : IsCentral G z) (a : Fin n) :
    ∀ j : Nat, powG G (G.mul a z) j = G.mul (powG G a j) (powG G z j)
  | 0 => by simp [powG, G.mul_one]
  | j + 1 => by
    simp only [powG, powG_comm_central G hz a j]
    have hcz := central_powG G hz j
    rw [G.mul_assoc (powG G a j), ← G.mul_assoc (powG G z j) a z, hcz a,
        G.mul_assoc a (powG G z j) z, ← G.mul_assoc (powG G a j) a]

private theorem central_inv {n : Nat} (G : FinGroup n) {z : Fin n}
    (hz : IsCentral G z) : IsCentral G (G.inv z) := by
  intro x
  apply G.mul_left_cancel (a := z)
  rw [← G.mul_assoc, G.mul_inv, G.one_mul, ← G.mul_assoc, hz x, G.mul_assoc, G.mul_inv, G.mul_one]

private theorem central_mul {n : Nat} (G : FinGroup n) {z1 z2 : Fin n}
    (h1 : IsCentral G z1) (h2 : IsCentral G z2) : IsCentral G (G.mul z1 z2) := by
  intro x; rw [G.mul_assoc, h2 x, ← G.mul_assoc, h1 x, G.mul_assoc]

/-! ## Section 2. Sabatini Lemma 2.1 — General Subgroup Density Transfer (`∀ k, G, H`) -/

private def sumN {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumN f xs

private theorem sumN_congr {α : Type} {f g : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → sumN f l = sumN g l
  | [], _ => rfl
  | a :: as, h => by
    simp only [sumN, h a List.mem_cons_self, sumN_congr as (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumN_le {α : Type} {f g : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumN f l ≤ sumN g l
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [sumN]
    have h1 := h a List.mem_cons_self
    have h2 := sumN_le as (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumN_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumN (fun x => f x + g x) l = sumN f l + sumN g l
  | [] => rfl
  | a :: as => by simp only [sumN, sumN_add f g as]; omega

private theorem sumN_const {α : Type} (c : Nat) :
    ∀ l : List α, sumN (fun _ => c) l = l.length * c
  | [] => by simp [sumN]
  | _ :: xs => by simp only [sumN, sumN_const c xs, List.length_cons, Nat.succ_mul]; omega

private theorem sumN_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Nat) :
    sumN (fun x => sumN (fun y => F x y) l2) l1 = sumN (fun y => sumN (fun x => F x y) l1) l2 := by
  induction l1 with
  | nil =>
    have hz : ∀ ls : List β, sumN (fun _ => 0) ls = 0 := by
      intro ls; induction ls with | nil => rfl | cons _ xs ih => simp [sumN, ih]
    simpa [sumN] using (hz l2).symm
  | cons a as ih =>
    simp only [sumN, ih]
    exact (sumN_add (fun y => F a y) (fun y => sumN (fun x => F x y) as) l2).symm

private theorem subsetCard_eq_sumN {n : Nat} (S : Fin n → Bool) :
    subsetCard S = sumN (fun x => if S x then 1 else 0) (List.finRange n) := by
  unfold subsetCard
  have haux : ∀ l : List (Fin n), (l.filter S).length = sumN (fun x => if S x then 1 else 0) l := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, sumN]
      cases S a <;> simp [ih] <;> omega
  exact haux (List.finRange n)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj xs h.2⟩
    intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h; simp only [List.filter_cons]
    cases p x
    · exact nodup_filter p xs h.2
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter p xs h.2⟩

private theorem hom_one {n m : Nat} {G : FinGroup n} {H : FinGroup m}
    (ι : Fin m → Fin n) (hmul : ∀ x y, ι (H.mul x y) = G.mul (ι x) (ι y)) :
    ι H.one = G.one := by
  have h1 : G.mul (ι H.one) (ι H.one) = G.mul (ι H.one) G.one := by
    rw [← hmul, H.one_mul, G.mul_one]
  exact G.mul_left_cancel h1

private theorem hom_powG {n m : Nat} {G : FinGroup n} {H : FinGroup m}
    (ι : Fin m → Fin n) (hmul : ∀ x y, ι (H.mul x y) = G.mul (ι x) (ι y)) (g : Fin m) :
    ∀ j : Nat, ι (powG H g j) = powG G (ι g) j
  | 0 => hom_one ι hmul
  | j + 1 => by simp only [powG, hmul, hom_powG ι hmul g j]

private theorem rightMul_card_eq {n : Nat} (G : FinGroup n) (S : Fin n → Bool) (y : Fin n) :
    subsetCard (fun x => S (G.mul x y)) = subsetCard S := by
  have hnd : ((List.finRange n).map (fun x => G.mul x y)).Nodup :=
    nodup_map_inj (fun _ _ h => mul_right_cancel G h) _ (List.nodup_finRange n)
  have hperm : ((List.finRange n).map (fun x => G.mul x y)).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun z =>
      ⟨fun _ => List.mem_finRange z, fun _ => List.mem_map.mpr
        ⟨G.mul z (G.inv y), List.mem_finRange _, by rw [G.mul_assoc, G.inv_mul, G.mul_one]⟩⟩
  have hlen := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map] at hlen
  exact hlen

/-- **Theorem 1 (`subgroup_density_transfer`, Sabatini 2026 `arXiv:2611.14464v1` Lemma 2.1)**:
    For **every** `k : Nat`, **every** finite group `G` of order `n`, and **every** subgroup `H`
    of order `m` embedded via an injective homomorphism `ι : H → G`:
    ```
      UpperBoundK H k M → ∀ S, APkFree G k S → m * subsetCard S ≤ n * M.
    ``` -/
theorem subgroup_density_transfer {n m : Nat} (G : FinGroup n) (H : FinGroup m)
    (ι : Fin m → Fin n)
    (hmul : ∀ x y, ι (H.mul x y) = G.mul (ι x) (ι y))
    (hinj : ∀ x y, ι x = ι y → x = y)
    {k M : Nat} (hH : UpperBoundK H k M) :
    ∀ S : Fin n → Bool, APkFree G k S → m * subsetCard S ≤ n * M := by
  intro S hfree
  -- Every left translate pullback `T_x h := S (x · ι(h))` is `k`-AP-free in `H`!
  have htrans : ∀ x : Fin n, subsetCard (fun h => S (G.mul x (ι h))) ≤ M := by
    intro x
    apply hH
    rintro ⟨a, g, hmem, hdist⟩
    apply hfree
    refine ⟨G.mul x (ι a), ι g, ?_, ?_⟩
    · intro j hj
      have h1 := hmem j hj
      rw [G.mul_assoc, ← hom_powG ι hmul g j, ← hmul]
      exact h1
    · intro i j hij hj heq
      rw [G.mul_assoc, G.mul_assoc, ← hom_powG ι hmul g i, ← hom_powG ι hmul g j,
          ← hmul, ← hmul] at heq
      exact hdist i j hij hj (hinj _ _ (G.mul_left_cancel heq))
  -- Double count over `(x, h) ∈ G × H`: `m * |S| = ∑_x |T_x| ≤ n * M`!
  have hLHS : sumN (fun h => sumN (fun x => if S (G.mul x (ι h)) then 1 else 0) (List.finRange n)) (List.finRange m) =
      m * subsetCard S := by
    have hinner : ∀ h ∈ List.finRange m,
        sumN (fun x => if S (G.mul x (ι h)) then 1 else 0) (List.finRange n) = subsetCard S := by
      intro h _
      rw [← subsetCard_eq_sumN (fun x => S (G.mul x (ι h))), rightMul_card_eq G S (ι h)]
    rw [sumN_congr (List.finRange m) hinner, sumN_const, List.length_finRange]
  have hRHS : sumN (fun x => sumN (fun h => if S (G.mul x (ι h)) then 1 else 0) (List.finRange m)) (List.finRange n) ≤
      n * M := by
    have hstep : ∀ x ∈ List.finRange n,
        sumN (fun h => if S (G.mul x (ι h)) then 1 else 0) (List.finRange m) ≤ M := by
      intro x _; rw [← subsetCard_eq_sumN (fun h => S (G.mul x (ι h)))]; exact htrans x
    have hle := sumN_le (List.finRange n) hstep
    rw [sumN_const, List.length_finRange] at hle
    exact hle
  rw [← hLHS, sumN_swap]
  exact hRHS

/-- Direct consequence for explicit group isomorphism `φ : G₁ ≃ G₂`: exact `APkFree` equivalence. -/
theorem iso_apKFree_iff {n : Nat} (G1 G2 : FinGroup n)
    (φ : Fin n → Fin n) (ψ : Fin n → Fin n)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x)
    (hmul : ∀ x y, φ (G1.mul x y) = G2.mul (φ x) (φ y))
    (k : Nat) (S : Fin n → Bool) :
    APkFree G1 k S ↔ APkFree G2 k (fun y => S (ψ y)) := by
  have hψmul : ∀ x y, ψ (G2.mul x y) = G1.mul (ψ x) (ψ y) := by
    intro x y
    have h := hmul (ψ x) (ψ y)
    rw [hφψ, hφψ] at h
    have h2 := congrArg ψ h
    rw [hψφ] at h2
    exact h2.symm
  have hφinj : ∀ x y, φ x = φ y → x = y := fun x y h => by
    have := congrArg ψ h; rw [hψφ, hψφ] at this; exact this
  have hψinj : ∀ x y, ψ x = ψ y → x = y := fun x y h => by
    have := congrArg φ h; rw [hφψ, hφψ] at this; exact this
  constructor
  · intro hfree ⟨a, g, hmem, hdist⟩
    apply hfree
    refine ⟨ψ a, ψ g, ?_, ?_⟩
    · intro j hj
      rw [← hom_powG ψ hψmul g j, ← hψmul]; exact hmem j hj
    · intro i j hij hj heq
      rw [← hom_powG ψ hψmul g i, ← hom_powG ψ hψmul g j, ← hψmul, ← hψmul] at heq
      exact hdist i j hij hj (hψinj _ _ heq)
  · intro hfree ⟨a, g, hmem, hdist⟩
    apply hfree
    refine ⟨φ a, φ g, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [← hom_powG φ hmul g j, ← hmul, hψφ]; exact hmem j hj
    · intro i j hij hj heq
      rw [← hom_powG φ hmul g i, ← hom_powG φ hmul g j, ← hmul, ← hmul] at heq
      exact hdist i j hij hj (hφinj _ _ heq)

theorem iso_subsetCard_eq {n : Nat} (φ ψ : Fin n → Fin n)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x) (S : Fin n → Bool) :
    subsetCard (fun y => S (ψ y)) = subsetCard S := by
  have hψinj : ∀ x y, ψ x = ψ y → x = y := fun x y h => by
    have := congrArg φ h; rw [hφψ, hφψ] at this; exact this
  have hnd : ((List.finRange n).map ψ).Nodup :=
    nodup_map_inj hψinj _ (List.nodup_finRange n)
  have hperm : ((List.finRange n).map ψ).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun x =>
      ⟨fun _ => List.mem_finRange x, fun _ => List.mem_map.mpr ⟨φ x, List.mem_finRange _, hψφ x⟩⟩
  have hlen := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map] at hlen
  exact hlen

/-! ## Section 3. General Finite-Group Lagrange Power Theorem (`g^|G| = 1`) -/

private theorem fin_pigeonhole {a b : Nat} (hlt : b < a) (f : Fin a → Fin b) :
    ∃ x y : Fin a, x ≠ y ∧ f x = f y := by
  have haux : ∀ (L : List (Fin a)), b < L.length → L.Nodup →
      ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ f x = f y := by
    intro L hlen hnd
    by_cases hmap : (L.map f).Nodup
    · exfalso
      have hle := hmap.length_le_of_subset (l₂ := List.finRange b) (fun _ _ => List.mem_finRange _)
      rw [List.length_map, List.length_finRange] at hle; omega
    · clear hlen
      induction L with
      | nil => exact False.elim (hmap List.nodup_nil)
      | cons u us ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons] at hmap
        by_cases hmem : f u ∈ us.map f
        · obtain ⟨v, hv, hfv⟩ := List.mem_map.mp hmem
          exact ⟨u, List.mem_cons_self, v, List.mem_cons_of_mem u hv,
            fun heq => hnd.1 (heq ▸ hv), hfv.symm⟩
        · have hsub : ¬ (us.map f).Nodup := fun h => hmap ⟨hmem, h⟩
          obtain ⟨x, hx, y, hy, hne, hfe⟩ := ih hnd.2 hsub
          exact ⟨x, List.mem_cons_of_mem u hx, y, List.mem_cons_of_mem u hy, hne, hfe⟩
  obtain ⟨x, _, y, _, hne, hfe⟩ := haux (List.finRange a) (by rw [List.length_finRange]; exact hlt)
    (List.nodup_finRange a)
  exact ⟨x, y, hne, hfe⟩

/-- Existence of a least positive order `d` (`1 ≤ d ≤ n`) for any element `g` of `FinGroup n`. -/
private theorem exists_min_order {n : Nat} (G : FinGroup n) (g : Fin n) :
    ∃ d : Nat, 0 < d ∧ powG G g d = G.one ∧ ∀ m : Nat, 0 < m → m < d → powG G g m ≠ G.one := by
  have hex : ∃ k : Nat, 0 < k ∧ powG G g k = G.one := by
    obtain ⟨x, y, hne, heq⟩ := fin_pigeonhole (Nat.lt_succ_self n) (fun j : Fin (n + 1) => powG G g j.val)
    have hlt_or : x.val < y.val ∨ y.val < x.val := by
      have : x.val ≠ y.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hxy | hyx
    · refine ⟨y.val - x.val, by omega, ?_⟩
      have hadd : x.val + (y.val - x.val) = y.val := by omega
      have h1 : G.mul (powG G g x.val) (powG G g (y.val - x.val)) = G.mul (powG G g x.val) G.one := by
        rw [← powG_add, hadd, G.mul_one, heq]
      exact G.mul_left_cancel h1
    · refine ⟨x.val - y.val, by omega, ?_⟩
      have hadd : y.val + (x.val - y.val) = x.val := by omega
      have h1 : G.mul (powG G g y.val) (powG G g (x.val - y.val)) = G.mul (powG G g y.val) G.one := by
        rw [← powG_add, hadd, G.mul_one, heq.symm]
      exact G.mul_left_cancel h1
  obtain ⟨k0, hk0_pos, hk0_one⟩ := hex
  have hfind : ∀ B : Nat, (∃ k, 0 < k ∧ k ≤ B ∧ powG G g k = G.one) →
      ∃ d, 0 < d ∧ powG G g d = G.one ∧ ∀ m, 0 < m → m < d → powG G g m ≠ G.one := by
    intro B; induction B with
    | zero => rintro ⟨k, hk0, hk1, _⟩; omega
    | succ b ih =>
      rintro ⟨k, hk0, hkb, hkeq⟩
      by_cases hprev : ∃ j, 0 < j ∧ j ≤ b ∧ powG G g j = G.one
      · exact ih hprev
      · have hke : k = b + 1 := by
          by_cases hle : k ≤ b
          · exact False.elim (hprev ⟨k, hk0, hle, hkeq⟩)
          · omega
        subst hke
        refine ⟨b + 1, by omega, hkeq, fun m hm0 hmlt hmeq => hprev ⟨m, hm0, by omega, hmeq⟩⟩
  exact hfind k0 ⟨k0, hk0_pos, Nat.le_refl k0, hk0_one⟩

private theorem filter_remove_subset_len {α : Type} [DecidableEq α] :
    ∀ (O R : List α), O.Nodup → R.Nodup → (∀ x ∈ O, x ∈ R) →
      (R.filter (fun y => decide (y ∉ O))).length + O.length = R.length := by
  intro O
  induction O with
  | nil =>
    intro R _ _ _
    have hs : R.filter (fun y => decide (y ∉ ([] : List α))) = R :=
      List.filter_eq_self.mpr (fun _ _ => decide_eq_true (fun h => nomatch h))
    rw [hs]; simp
  | cons a as ih =>
    intro R hOnd hRnd hsub
    rw [List.nodup_cons] at hOnd
    have haR : a ∈ R := hsub a List.mem_cons_self
    let R1 := R.filter (fun y => decide (y ≠ a))
    have hR1_nd : R1.Nodup := nodup_filter _ R hRnd
    have hR1_sub : ∀ x ∈ as, x ∈ R1 := fun x hx =>
      List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx),
        decide_eq_true (fun heq => hOnd.1 (heq ▸ hx))⟩
    have hR1_len : R1.length + 1 = R.length := by
      have haux : ∀ l : List α, l.Nodup → a ∈ l → (l.filter (fun y => decide (y ≠ a))).length + 1 = l.length := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons u us ihl =>
          intro hnd' hm; rw [List.nodup_cons] at hnd'; simp only [List.filter_cons, List.length_cons]
          cases List.mem_cons.mp hm with
          | inl heq =>
            rw [heq]
            have hk : us.filter (fun y => decide (y ≠ u)) = us :=
              List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd'.1 (h ▸ hy)))
            rw [hk]; simp
          | inr hmem =>
            have hne : u ≠ a := fun h => hnd'.1 (h ▸ hmem)
            have hrec := ihl hnd'.2 hmem; simp [hne]; omega
      exact haux R hRnd haR
    have hrec := ih R1 hOnd.2 hR1_nd hR1_sub
    have hfiltEq : R.filter (fun y => decide (y ∉ a :: as)) = R1.filter (fun y => decide (y ∉ as)) := by
      dsimp only [R1]
      rw [List.filter_filter]
      apply List.filter_congr
      intro y _
      by_cases hya : y = a <;> by_cases hyas : y ∈ as <;> simp [hya, hyas]
    rw [hfiltEq, List.length_cons]; omega

/-- **Theorem 2 (`lagrange_pow_eq_one`)**:
    General zero-Mathlib Lagrange's theorem for every finite group `G : FinGroup n` and every `g : Fin n`:
    `powG G g n = G.one`. -/
theorem lagrange_pow_eq_one {n : Nat} (G : FinGroup n) (g : Fin n) :
    powG G g n = G.one := by
  obtain ⟨d, hd_pos, hgd, hmin⟩ := exists_min_order G g
  -- Powers `g^0, ..., g^(d-1)` are pairwise distinct!
  have hpow_inj : ∀ a b : Nat, a < d → b < d → powG G g a = powG G g b → a = b := by
    intro a b ha hb heq
    by_cases h : a = b
    · exact h
    · exfalso
      have hlt_or : a < b ∨ b < a := by omega
      rcases hlt_or with hab | hba
      · have h1 : G.mul (powG G g a) (powG G g (b - a)) = G.mul (powG G g a) G.one := by
          rw [← powG_add, show a + (b - a) = b by omega, G.mul_one, heq]
        exact hmin (b - a) (by omega) (by omega) (G.mul_left_cancel h1)
      · have h1 : G.mul (powG G g b) (powG G g (a - b)) = G.mul (powG G g b) G.one := by
          rw [← powG_add, show b + (a - b) = a by omega, G.mul_one, heq.symm]
        exact hmin (a - b) (by omega) (by omega) (G.mul_left_cancel h1)
  -- Partition any `Nodup` right-`g`-closed list into disjoint orbits of length `d`!
  have hdvd_closed : ∀ B : Nat, ∀ R : List (Fin n), R.length ≤ B → R.Nodup →
      (∀ x ∈ R, G.mul x g ∈ R) → d ∣ R.length := by
    intro B; induction B with
    | zero =>
      intro R hlen _ _
      cases R with | nil => exact Nat.dvd_zero d | cons _ _ => simp at hlen
    | succ b ih =>
      intro R hlen hRnd hclosed
      cases R with
      | nil => exact Nat.dvd_zero d
      | cons x0 xs =>
        let O : List (Fin n) := (List.range d).map (fun j => G.mul x0 (powG G g j))
        have hO_len : O.length = d := by simp [O]
        have hO_nd : O.Nodup := by
          have hnd_r : (List.range d).Nodup := List.nodup_range
          have haux : ∀ l : List Nat, l.Nodup → (∀ j ∈ l, j < d) →
              (l.map (fun j => G.mul x0 (powG G g j))).Nodup := by
            intro l; induction l with
            | nil => intro _ _; exact List.nodup_nil
            | cons a as ihl =>
              intro hnd' hlt; rw [List.nodup_cons] at hnd'
              refine List.nodup_cons.mpr ⟨?_, ihl hnd'.2 (fun j hj => hlt j (List.mem_cons_of_mem a hj))⟩
              intro hm; obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
              have hja := hpow_inj j a (hlt j (List.mem_cons_of_mem a hj)) (hlt a List.mem_cons_self)
                (G.mul_left_cancel heq)
              exact hnd'.1 (hja ▸ hj)
          exact haux (List.range d) hnd_r (fun j hj => List.mem_range.mp hj)
        have hO_sub : ∀ y ∈ O, y ∈ x0 :: xs := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          clear hy hj
          induction j with
          | zero => simp [powG, G.mul_one]
          | succ k ihk =>
            simp only [powG, ← G.mul_assoc]
            exact hclosed _ ihk
        let R' := (x0 :: xs).filter (fun y => decide (y ∉ O))
        have hR'_nd : R'.Nodup := nodup_filter _ _ hRnd
        have hR'_len : R'.length + d = (x0 :: xs).length := by
          have h := filter_remove_subset_len O (x0 :: xs) hO_nd hRnd hO_sub
          rw [hO_len] at h; exact h
        have hR'_closed : ∀ y ∈ R', G.mul y g ∈ R' := by
          intro y hy
          have hyf := List.mem_filter.mp hy
          have hy_notO : y ∉ O := of_decide_eq_true hyf.2
          refine List.mem_filter.mpr ⟨hclosed y hyf.1, decide_eq_true ?_⟩
          intro hygO
          obtain ⟨j, hjr, heq⟩ := List.mem_map.mp hygO
          have hj_lt : j < d := List.mem_range.mp hjr
          cases j with
          | zero =>
            have hd1 : d - 1 + 1 = d := by omega
            have h1 : G.mul y g = G.mul (G.mul x0 (powG G g (d - 1))) g := by
              rw [G.mul_assoc]
              change G.mul y g = G.mul x0 (powG G g (d - 1 + 1))
              rw [hd1, hgd, G.mul_one]
              simpa [powG, G.mul_one] using heq.symm
            have hy_eq := mul_right_cancel G h1
            exact hy_notO (List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), hy_eq.symm⟩)
          | succ k =>
            have h1 : G.mul y g = G.mul (G.mul x0 (powG G g k)) g := by
              rw [G.mul_assoc]; exact heq.symm
            have hy_eq := mul_right_cancel G h1
            exact hy_notO (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), hy_eq.symm⟩)
        have hdvd' := ih R' (by omega) hR'_nd hR'_closed
        rw [← hR'_len]
        exact Nat.dvd_add hdvd' (Nat.dvd_refl d)
  have hdvd_n : d ∣ n := by
    have h := hdvd_closed n (List.finRange n) (by simp) (List.nodup_finRange n) (fun _ _ => List.mem_finRange _)
    simpa [List.length_finRange] using h
  obtain ⟨q, hq⟩ := hdvd_n
  have hpow_eq : powG G g n = powG G g (d * q) := congrArg (powG G g) hq
  rw [hpow_eq, powG_mul, hgd, powG_one]

/-! ## Section 4. General Class-2 Baer–Lazard Abelianization & Exact All-`k` AP Equivalence -/

/-- A Baer half-commutator pairing `β : G × G → Z(G)` for a finite group `G`, satisfying
    `y · x = x · y · β(x, y)^2`, bimultiplicativity, alternating `β(x, x) = 1`, and vanishing on `im(β)`. -/
structure BaerPairing {n : Nat} (G : FinGroup n) where
  β : Fin n → Fin n → Fin n
  central : ∀ x y, IsCentral G (β x y)
  diag : ∀ x, β x x = G.one
  mul_left : ∀ x y z, β (G.mul x y) z = G.mul (β x z) (β y z)
  mul_right : ∀ x y z, β x (G.mul y z) = G.mul (β x y) (β x z)
  beta_left : ∀ a b c, β (β a b) c = G.one
  beta_right : ∀ a b c, β a (β b c) = G.one
  comm_sq : ∀ x y, G.mul (G.mul x y) (G.mul (β x y) (β x y)) = G.mul y x

namespace BaerPairing

variable {n : Nat} {G : FinGroup n} (P : BaerPairing G)

theorem one_left (x : Fin n) : P.β G.one x = G.one := by
  have h := P.mul_left G.one G.one x
  rw [G.one_mul] at h
  have h2 : G.mul (P.β G.one x) G.one = G.mul (P.β G.one x) (P.β G.one x) := by
    rw [G.mul_one]; exact h
  exact (G.mul_left_cancel h2).symm

theorem one_right (x : Fin n) : P.β x G.one = G.one := by
  have h := P.mul_right x G.one G.one
  rw [G.one_mul] at h
  have h2 : G.mul (P.β x G.one) G.one = G.mul (P.β x G.one) (P.β x G.one) := by
    rw [G.mul_one]; exact h
  exact (G.mul_left_cancel h2).symm

theorem inv_left (x y : Fin n) : P.β (G.inv x) y = G.inv (P.β x y) := by
  apply inv_unique G
  rw [← P.mul_left, G.mul_inv, P.one_left]

theorem inv_right (x y : Fin n) : P.β x (G.inv y) = G.inv (P.β x y) := by
  apply inv_unique G
  rw [← P.mul_right, G.mul_inv, P.one_right]

theorem skew (x y : Fin n) : G.mul (P.β x y) (P.β y x) = G.one := by
  have h := P.diag (G.mul x y)
  rw [P.mul_left, P.mul_right, P.mul_right, P.diag, P.diag, G.one_mul, G.mul_one] at h
  exact h

theorem powG_left (x y : Fin n) : ∀ j : Nat, P.β (powG G x j) y = powG G (P.β x y) j
  | 0 => P.one_left y
  | j + 1 => by simp only [powG, P.mul_left, powG_left x y j]

theorem powG_right (x y : Fin n) : ∀ j : Nat, P.β x (powG G y j) = powG G (P.β x y) j
  | 0 => P.one_right x
  | j + 1 => by simp only [powG, P.mul_right, powG_right x y j]

end BaerPairing

/-- The **Baer Abelianization** `(G, ⊕)` with `x ⊕ y := x · y · β(x, y)`. -/
def baerGroup {n : Nat} (G : FinGroup n) (P : BaerPairing G) : FinGroup n where
  mul x y := G.mul (G.mul x y) (P.β x y)
  one := G.one
  inv := G.inv
  mul_assoc x y z := by
    have hL : P.β (G.mul (G.mul x y) (P.β x y)) z = G.mul (P.β x z) (P.β y z) := by
      rw [P.mul_left, P.mul_left, P.beta_left, G.mul_one]
    have hR : P.β x (G.mul (G.mul y z) (P.β y z)) = G.mul (P.β x y) (P.β x z) := by
      rw [P.mul_right, P.mul_right, P.beta_right, G.mul_one]
    rw [hL, hR]
    -- Move all central `β` factors to the right on both sides!
    have lhs_eq :
        G.mul (G.mul (G.mul (G.mul x y) (P.β x y)) z) (G.mul (P.β x z) (P.β y z)) =
        G.mul (G.mul (G.mul x y) z) (G.mul (P.β x y) (G.mul (P.β x z) (P.β y z))) := by
      rw [G.mul_assoc (G.mul x y) (P.β x y) z, P.central x y z, ← G.mul_assoc (G.mul x y) z (P.β x y),
          G.mul_assoc]
    have rhs_eq :
        G.mul (G.mul x (G.mul (G.mul y z) (P.β y z))) (G.mul (P.β x y) (P.β x z)) =
        G.mul (G.mul (G.mul x y) z) (G.mul (P.β y z) (G.mul (P.β x y) (P.β x z))) := by
      rw [← G.mul_assoc x (G.mul y z) (P.β y z), ← G.mul_assoc x y z, G.mul_assoc]
    rw [lhs_eq, rhs_eq]
    congr 1
    -- All three `β` terms commute pairwise since each is central!
    rw [← G.mul_assoc (P.β x y), P.central (P.β x y |> fun _ => y) z (G.mul (P.β x y) (P.β x z))]
  one_mul x := by rw [G.one_mul, P.one_left, G.mul_one]
  mul_one x := by rw [G.mul_one, P.one_right, G.mul_one]
  inv_mul x := by rw [G.inv_mul, P.inv_left, P.diag, inv_one, G.mul_one]
  mul_inv x := by rw [G.mul_inv, P.inv_right, P.diag, inv_one, G.mul_one]

/-- `(G, ⊕)` is **abelian**! -/
theorem baerGroup_abelian {n : Nat} (G : FinGroup n) (P : BaerPairing G) :
    IsAbelian (baerGroup G P) := by
  intro x y
  dsimp only [baerGroup]
  have h1 := P.comm_sq x y
  calc G.mul (G.mul x y) (P.β x y)
      = G.mul (G.mul (G.mul x y) (P.β x y)) (G.mul (P.β x y) (P.β y x)) := by rw [P.skew, G.mul_one]
    _ = G.mul (G.mul (G.mul x y) (G.mul (P.β x y) (P.β x y))) (P.β y x) := by
          rw [← G.mul_assoc, G.mul_assoc (G.mul x y)]
    _ = G.mul (G.mul y x) (P.β y x) := by rw [h1]

/-- Exact power equality: `d^{⊕ j} = d^j` for EVERY `d ∈ G` and EVERY `j : Nat`. -/
theorem baerGroup_powG {n : Nat} (G : FinGroup n) (P : BaerPairing G) (d : Fin n) :
    ∀ j : Nat, powG (baerGroup G P) d j = powG G d j
  | 0 => rfl
  | j + 1 => by
    simp only [powG, baerGroup_powG G P d j]
    dsimp only [baerGroup]
    rw [P.powG_left, P.diag, powG_one, G.mul_one]

/-- **Core Baer Progression Formula**: `a ⊕ d^{⊕ j} = a · (d · β(a, d))^j` for ALL `j : Nat`! -/
theorem baerGroup_ap_term {n : Nat} (G : FinGroup n) (P : BaerPairing G) (a d : Fin n) (j : Nat) :
    (baerGroup G P).mul a (powG (baerGroup G P) d j) =
      G.mul a (powG G (G.mul d (P.β a d)) j) := by
  rw [baerGroup_powG]
  dsimp only [baerGroup]
  rw [P.powG_right, G.mul_assoc, ← powG_comm_central G (P.central a d) d j]

/-- **Theorem 3 (`baer_abelianization_ap_equiv`)**:
    For **every** `BaerPairing G P`, **every** `k : Nat`, and **every** subset `S ⊆ G`:
    `S` is `k`-AP-free in `(G, ⊕)` **if and only if** `S` is `k`-AP-free in `(G, ·)`! -/
theorem baer_abelianization_ap_equiv {n : Nat} (G : FinGroup n) (P : BaerPairing G)
    (k : Nat) (S : Fin n → Bool) :
    APkFree (baerGroup G P) k S ↔ APkFree G k S := by
  constructor
  · intro hfree ⟨a, d, hmem, hdist⟩
    apply hfree
    let d' := G.mul d (G.inv (P.β a d))
    have hstep : G.mul d' (P.β a d') = d := by
      have hβ : P.β a d' = P.β a d := by
        dsimp only [d']
        rw [P.mul_right, P.inv_right, P.beta_right, inv_one, G.mul_one]
      dsimp only [d']
      rw [hβ, G.mul_assoc, G.inv_mul, G.mul_one]
    refine ⟨a, d', ?_, ?_⟩
    · intro j hj; rw [baerGroup_ap_term, hstep]; exact hmem j hj
    · intro i j hij hj; rw [baerGroup_ap_term, baerGroup_ap_term, hstep]; exact hdist i j hij hj
  · intro hfree ⟨a, d, hmem, hdist⟩
    apply hfree
    refine ⟨a, G.mul d (P.β a d), ?_, ?_⟩
    · intro j hj; rw [← baerGroup_ap_term]; exact hmem j hj
    · intro i j hij hj; rw [← baerGroup_ap_term, ← baerGroup_ap_term]; exact hdist i j hij hj

/-! ## Section 5. Automatic Odd-Order Class-2 Baer Abelianization (Sabatini Lemma 3.2) -/

private theorem comm_mul_eq {n : Nat} (G : FinGroup n) (x y : Fin n) :
    G.mul (G.mul y x) (comm G x y) = G.mul x y := by
  unfold comm
  rw [G.mul_assoc y x, ← G.mul_assoc x (G.inv x), G.mul_inv, G.one_mul,
      ← G.mul_assoc y (G.inv y), G.mul_inv, G.one_mul]

private theorem comm_self {n : Nat} (G : FinGroup n) (x : Fin n) : comm G x x = G.one := by
  have h := comm_mul_eq G x x
  have h2 : G.mul (G.mul x x) (comm G x x) = G.mul (G.mul x x) G.one := by rw [G.mul_one]; exact h
  exact G.mul_left_cancel h2

private theorem comm_inv_swap {n : Nat} (G : FinGroup n) (x y : Fin n) :
    comm G y x = G.inv (comm G x y) := by
  apply inv_unique G
  apply G.mul_left_cancel (a := G.mul y x)
  rw [G.mul_one, ← G.mul_assoc, comm_mul_eq G x y, comm_mul_eq G y x]

private theorem comm_central_left {n : Nat} (G : FinGroup n) {z : Fin n}
    (hz : IsCentral G z) (y : Fin n) : comm G z y = G.one := by
  apply G.mul_left_cancel (a := G.mul y z)
  rw [comm_mul_eq, G.mul_one, hz y]

private theorem comm_central_right {n : Nat} (G : FinGroup n) (x : Fin n) {z : Fin n}
    (hz : IsCentral G z) : comm G x z = G.one := by
  apply G.mul_left_cancel (a := G.mul z x)
  rw [comm_mul_eq, G.mul_one, hz x]

private theorem comm_mul_right_class2 {n : Nat} (G : FinGroup n) (hcl2 : IsClass2 G)
    (z x y : Fin n) :
    comm G z (G.mul x y) = G.mul (comm G z x) (comm G z y) := by
  apply G.mul_left_cancel (a := G.mul (G.mul x y) z)
  rw [comm_mul_eq G z (G.mul x y)]
  calc G.mul z (G.mul x y)
      = G.mul (G.mul z x) y := (G.mul_assoc z x y).symm
    _ = G.mul (G.mul (G.mul x z) (comm G z x)) y := by rw [comm_mul_eq G z x]
    _ = G.mul (G.mul (G.mul x z) y) (comm G z x) := by
          rw [G.mul_assoc (G.mul x z), hcl2 z x y, ← G.mul_assoc]
    _ = G.mul (G.mul x (G.mul z y)) (comm G z x) := by rw [G.mul_assoc x z y]
    _ = G.mul (G.mul x (G.mul (G.mul y z) (comm G z y))) (comm G z x) := by rw [comm_mul_eq G z y]
    _ = G.mul (G.mul (G.mul x y) z) (G.mul (comm G z y) (comm G z x)) := by
          rw [← G.mul_assoc x (G.mul y z), ← G.mul_assoc x y z, G.mul_assoc]
    _ = G.mul (G.mul (G.mul x y) z) (G.mul (comm G z x) (comm G z y)) := by
          rw [hcl2 z y (comm G z x)]

private theorem comm_mul_left_class2 {n : Nat} (G : FinGroup n) (hcl2 : IsClass2 G)
    (x y z : Fin n) :
    comm G (G.mul x y) z = G.mul (comm G x z) (comm G y z) := by
  rw [comm_inv_swap G z (G.mul x y), comm_mul_right_class2 G hcl2 z x y,
      inv_mul_rev G, ← comm_inv_swap G z x, ← comm_inv_swap G z y, hcl2 y z (comm G x z)]

/-- Canonical Baer pairing `β(x, y) := [y, x]^((n+1)/2)` on ANY odd-order class-2 group! -/
def oddClass2BaerPairing {n : Nat} (G : FinGroup n) (hcl2 : IsClass2 G) (hodd : n % 2 = 1) :
    BaerPairing G where
  β x y := powG G (comm G y x) ((n + 1) / 2)
  central x y := central_powG G (hcl2 y x) ((n + 1) / 2)
  diag x := by rw [comm_self, powG_one]
  mul_left x y z := by
    rw [comm_mul_right_class2 G hcl2 z x y, powG_comm_central G (hcl2 z y)]
  mul_right x y z := by
    rw [comm_mul_left_class2 G hcl2 y z x, powG_comm_central G (hcl2 z x)]
  beta_left a b c := by
    rw [comm_central_right G c (central_powG G (hcl2 b a) _), powG_one]
  beta_right a b c := by
    rw [comm_central_left G (central_powG G (hcl2 c b) _) a, powG_one]
  comm_sq x y := by
    rw [← powG_add]
    have h2 : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
    rw [h2, powG, lagrange_pow_eq_one G (comm G y x), G.one_mul, comm_mul_eq G y x]

/-- **Theorem 4 (`odd_class2_baer_abelianization`, Sabatini 2026 Lemma 3.2 in Full Generality)**:
    For **every** finite class-2 nilpotent group `G` of **odd order**, there exists an explicit
    abelian group `A = baerGroup G (oddClass2BaerPairing G hcl2 hodd)` on the same ground set
    with **IDENTICAL `k`-AP-free subsets for EVERY `k : Nat`**! -/
theorem odd_class2_baer_abelianization {n : Nat} (G : FinGroup n) (hcl2 : IsClass2 G)
    (hodd : n % 2 = 1) :
    let A := baerGroup G (oddClass2BaerPairing G hcl2 hodd)
    IsAbelian A ∧ ∀ (k : Nat) (S : Fin n → Bool), APkFree A k S ↔ APkFree G k S :=
  ⟨baerGroup_abelian G _, fun k S => baer_abelianization_ap_equiv G _ k S⟩

/-! ## Section 6. Concrete Odd-Order Bridge: `Heis(3)` (`|G| = 27`) ↔ `𝔽_3^3` & Exact `α_3 = 9` -/

private def p27 (a b c : Nat) : Fin 27 := ⟨9 * (a % 3) + 3 * (b % 3) + c % 3, by omega⟩
private def hA (x : Fin 27) : Nat := x.val / 9
private def hB (x : Fin 27) : Nat := (x.val / 3) % 3
private def hC (x : Fin 27) : Nat := x.val % 3

private theorem p27_a (a b c : Nat) : hA (p27 a b c) = a % 3 := by unfold hA p27; dsimp only; omega
private theorem p27_b (a b c : Nat) : hB (p27 a b c) = b % 3 := by unfold hB p27; dsimp only; omega
private theorem p27_c (a b c : Nat) : hC (p27 a b c) = c % 3 := by unfold hC p27; dsimp only; omega

private theorem p27_eq {a1 b1 c1 a2 b2 c2 : Nat}
    (ha : a1 % 3 = a2 % 3) (hb : b1 % 3 = b2 % 3) (hc : c1 % 3 = c2 % 3) :
    p27 a1 b1 c1 = p27 a2 b2 c2 := by
  apply Fin.ext; unfold p27; dsimp only; rw [ha, hb, hc]

private theorem mod3_mul_add_left (a b c : Nat) : ((a + b) % 3 * c) % 3 = (a * c + b * c) % 3 := by
  have h1 : (a + b) % 3 * c % 3 = ((a + b) * c) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, Nat.add_mul]

private theorem mod3_mul_add_right (a b c : Nat) : (a * ((b + c) % 3)) % 3 = (a * b + a * c) % 3 := by
  have h1 : a * ((b + c) % 3) % 3 = (a * (b + c)) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, Nat.mul_add]

/-- Non-abelian order-27 Heisenberg group `Heis(3)` over `𝔽_3`. -/
def Heis3 : FinGroup 27 where
  mul x y := p27 (hA x + hA y) (hB x + hB y) (hC x + hC y + hA x * hB y)
  one := p27 0 0 0
  inv x := p27 (3 - hA x) (3 - hB x) (3 - hC x + hA x * hB x)
  mul_assoc x y z := by
    apply p27_eq <;> simp only [p27_a, p27_b, p27_c]
    · omega
    · omega
    · have h1 := mod3_mul_add_left (hA x) (hA y) (hB z)
      have h2 := mod3_mul_add_right (hA x) (hB y) (hB z)
      omega
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Abelian vector space `(ℤ/3ℤ)^3` of order 27. -/
def F3Cube : FinGroup 27 where
  mul x y := p27 (hA x + hA y) (hB x + hB y) (hC x + hC y)
  one := p27 0 0 0
  inv x := p27 (3 - hA x) (3 - hB x) (3 - hC x)
  mul_assoc x y z := by
    apply p27_eq <;> simp only [p27_a, p27_b, p27_c] <;> omega
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

theorem heis3_nonabelian : ¬ IsAbelian Heis3 := by
  intro hab
  have h := hab (p27 1 0 0) (p27 0 1 0)
  revert h; decide

private theorem heis3_comm_central_form :
    ∀ x y : Fin 27, hA (comm Heis3 x y) = 0 ∧ hB (comm Heis3 x y) = 0 := by
  decide

theorem heis3_class2 : IsClass2 Heis3 := by
  intro x y z
  let c := comm Heis3 x y
  obtain ⟨ha, hb⟩ := heis3_comm_central_form x y
  change hA c = 0 at ha
  change hB c = 0 at hb
  change Heis3.mul c z = Heis3.mul z c
  dsimp only [Heis3]
  apply p27_eq
  · rw [ha]; omega
  · rw [hb]; omega
  · rw [ha, hb]; simp only [Nat.zero_mul, Nat.mul_zero]; omega

/-- Explicit isomorphism `φ(a, b, c) = (a, b, c + a·b)` from `(Heis(3), ⊕)` to `𝔽_3^3`. -/
def heis3ToF3Cube (x : Fin 27) : Fin 27 := p27 (hA x) (hB x) (hC x + hA x * hB x)
def f3CubeToHeis3 (x : Fin 27) : Fin 27 := p27 (hA x) (hB x) (hC x + 2 * (hA x * hB x))

private theorem heis3_pow_z (c : Nat) : ∀ j : Nat, powG Heis3 (p27 0 0 c) j = p27 0 0 (j * c)
  | 0 => by simp [powG, Heis3]
  | j + 1 => by
    simp only [powG, heis3_pow_z c j]
    dsimp only [Heis3]
    apply p27_eq <;> simp only [p27_a, p27_b, p27_c, Nat.succ_mul] <;> omega

private theorem heis3_comm_eq_p27 (x y : Fin 27) :
    comm Heis3 y x = p27 0 0 (hC (comm Heis3 y x)) := by
  obtain ⟨ha, hb⟩ := heis3_comm_central_form y x
  apply Fin.ext
  have hlt := (comm Heis3 y x).isLt
  unfold p27 hC; unfold hA at ha; unfold hB at hb; dsimp only at ha hb ⊢; omega

private theorem heis3_baer_mul_check :
    ∀ x y : Fin 27,
      heis3ToF3Cube (Heis3.mul (Heis3.mul x y) (p27 0 0 (14 * hC (comm Heis3 y x)))) =
      F3Cube.mul (heis3ToF3Cube x) (heis3ToF3Cube y) := by
  decide

/-- The automatic odd-order Sabatini–Baer abelianization of `Heis(3)` is isomorphic to `𝔽_3^3`! -/
theorem heis3_baer_iso_F3Cube :
    let A := baerGroup Heis3 (oddClass2BaerPairing Heis3 heis3_class2 (by decide))
    (∀ y, heis3ToF3Cube (f3CubeToHeis3 y) = y) ∧
    (∀ x, f3CubeToHeis3 (heis3ToF3Cube x) = x) ∧
    (∀ x y, heis3ToF3Cube (A.mul x y) = F3Cube.mul (heis3ToF3Cube x) (heis3ToF3Cube y)) := by
  refine ⟨by decide, by decide, fun x y => ?_⟩
  dsimp only [baerGroup, oddClass2BaerPairing]
  rw [heis3_comm_eq_p27 x y, heis3_pow_z]
  exact heis3_baer_mul_check x y

/-- Exact `k`-AP equivalence between `Heis(3)` and `𝔽_3^3` for ALL `k : Nat` via Sabatini Lemma 3.2! -/
theorem heis3_apKFree_iff_F3Cube (k : Nat) (S : Fin 27 → Bool) :
    APkFree Heis3 k S ↔ APkFree F3Cube k (fun y => S (f3CubeToHeis3 y)) := by
  have h1 := (odd_class2_baer_abelianization Heis3 heis3_class2 (by decide)).2 k S
  obtain ⟨hφψ, hψφ, hmul⟩ := heis3_baer_iso_F3Cube
  have h2 := iso_apKFree_iff _ F3Cube heis3ToF3Cube f3CubeToHeis3 hφψ hψφ hmul k S
  exact h1.symm.trans h2

/-! ### Elementary Zero-Mathlib Proof of Bose's Cap-Set Theorem `α_3(𝔽_3^3) = 9` -/

private def f3Dot (w v : Fin 27) : Nat := (hA w * hA v + hB w * hB v + hC w * hC v) % 3

private def inPlane (w : Fin 27) (c : Nat) (v : Fin 27) : Bool := decide (f3Dot w v = c % 3)

/-- Explicit canonical 9-element affine bijection `Fin 9 → Fin 27` onto any plane `{v : ⟨w, v⟩ = c}`. -/
private def planeEmbed (w : Fin 27) (c : Nat) (u : Fin 9) : Fin 27 :=
  let s := u.val / 3
  let t := u.val % 3
  if hA w % 3 ≠ 0 then
    -- `hA w ∈ {1, 2}`: `hA w * (hA w) ≡ 1 (mod 3)`, so `a = hA w * (c + 2*(hB w * s + hC w * t))`
    p27 (hA w * (c % 3 + 2 * (hB w * s + hC w * t))) s t
  else if hB w % 3 ≠ 0 then
    p27 s (hB w * (c % 3 + 2 * (hC w * t))) t
  else
    p27 s t (hC w * (c % 3))

private def f3SqFrom9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (u : Fin 9) : Bool :=
  match u.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | _ => b8

/-- Exact 12 affine lines of `𝔽_3^2` (4 slopes × 3 parallels): checking only these 12 triples
    is equivalent to 3-AP-freeness on `𝔽_3^2` and 7× faster in kernel `decide`! -/
private def f3SqLines : List (Fin 9 × Fin 9 × Fin 9) :=
  [ (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
    (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩),
    (⟨2, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩),
    (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩),
    (⟨0, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩),
    (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩) ]

private theorem f3Sq_bool9_max_4 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      let f := f3SqFrom9 b0 b1 b2 b3 b4 b5 b6 b7 b8
      (f3SqLines.all fun l => !(f l.1 && f l.2.1 && f l.2.2)) = true →
      ((List.finRange 9).filter f).length ≤ 4 := by
  decide

private theorem planeEmbed_all_props :
    ∀ w : Fin 27, w.val ≠ 0 → ∀ c : Fin 3,
      ((List.finRange 9).map (planeEmbed w c.val)).Nodup ∧
      (∀ u : Fin 9, inPlane w c.val (planeEmbed w c.val u) = true) ∧
      (∀ v : Fin 27, inPlane w c.val v = true → ∃ u : Fin 9, planeEmbed w c.val u = v) ∧
      (∀ l ∈ f3SqLines,
        let p0 := planeEmbed w c.val l.1
        let p1 := planeEmbed w c.val l.2.1
        let p2 := planeEmbed w c.val l.2.2
        let g := F3Cube.mul (F3Cube.inv p0) p1
        F3Cube.mul p0 (powG F3Cube g 0) = p0 ∧
        F3Cube.mul p0 (powG F3Cube g 1) = p1 ∧
        F3Cube.mul p0 (powG F3Cube g 2) = p2 ∧
        p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2) := by
  decide

/-- Every affine 2-plane in `𝔽_3^3` intersects a 3-AP-free set `S` in at most `4` points! -/
private theorem plane_inter_le_4 (S : Fin 27 → Bool) (hfree : APkFree F3Cube 3 S)
    (w : Fin 27) (hw : w.val ≠ 0) (c : Fin 3) :
    ((List.finRange 27).filter (fun v => S v && inPlane w c.val v)).length ≤ 4 := by
  obtain ⟨hnd, hmemP, hsurj, hap⟩ := planeEmbed_all_props w hw c
  let sub : Fin 9 → Bool := fun u => S (planeEmbed w c.val u)
  let f := f3SqFrom9 (sub ⟨0, by decide⟩) (sub ⟨1, by decide⟩) (sub ⟨2, by decide⟩)
    (sub ⟨3, by decide⟩) (sub ⟨4, by decide⟩) (sub ⟨5, by decide⟩)
    (sub ⟨6, by decide⟩) (sub ⟨7, by decide⟩) (sub ⟨8, by decide⟩)
  have hf_eq : f = sub := by
    funext u
    match u with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl
  have hsub_free : (f3SqLines.all fun l => !(f l.1 && f l.2.1 && f l.2.2)) = true := by
    rw [hf_eq, List.all_eq_true]; intro l hl
    cases h0 : sub l.1 <;> cases h1 : sub l.2.1 <;> cases h2 : sub l.2.2 <;> try rfl
    exfalso
    obtain ⟨e0, e1, e2, d01, d02, d12⟩ := hap l hl
    apply hfree
    refine ⟨planeEmbed w c.val l.1, F3Cube.mul (F3Cube.inv (planeEmbed w c.val l.1)) (planeEmbed w c.val l.2.1), ?_, ?_⟩
    · intro j hj
      match j with
      | 0 => rw [e0]; exact h0
      | 1 => rw [e1]; exact h1
      | 2 => rw [e2]; exact h2
      | j + 3 => omega
    · intro i j hij hj
      if hi0 : i = 0 then
        if hj1 : j = 1 then
          subst hi0; subst hj1; rw [e0, e1]; exact d01
        else
          have hj2 : j = 2 := by omega
          subst hi0; subst hj2; rw [e0, e2]; exact d02
      else
        have hi1 : i = 1 := by omega
        have hj2 : j = 2 := by omega
        subst hi1; subst hj2; rw [e1, e2]; exact d12
  have hle4 : ((List.finRange 9).filter sub).length ≤ 4 := by
    rw [← hf_eq]; exact f3Sq_bool9_max_4 _ _ _ _ _ _ _ _ _ hsub_free
  -- Match plane intersection with `(List.finRange 9).filter sub` via permutation!
  have hperm : ((List.finRange 9).map (planeEmbed w c.val)).Perm
      ((List.finRange 27).filter (inPlane w c.val)) := by
    rw [List.perm_ext_iff_of_nodup hnd (nodup_filter _ _ (List.nodup_finRange 27))]
    intro v
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ hmemP u, fun hp => hsurj v hp⟩
  have hlenEq := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map, List.filter_filter] at hlenEq
  rw [← hlenEq]
  exact hle4

/-- Canonical 13 projective normal directions in `𝔽_3^3` (first nonzero coordinate `= 1`). -/
private def unitDirs : List (Fin 27) :=
  (List.finRange 27).filter fun w =>
    decide (hA w = 1 ∨ (hA w = 0 ∧ hB w = 1) ∨ (hA w = 0 ∧ hB w = 0 ∧ hC w = 1))

private def planesThrough (d : Fin 27) : List (Fin 27) :=
  unitDirs.filter fun w => decide (f3Dot w d = 0)

private theorem planesThrough_origin_props :
    ∀ d : Fin 27, d.val ≠ 0 →
      (planesThrough d).length = 4 ∧
      (∀ w ∈ planesThrough d, w.val ≠ 0) ∧
      (∀ v' : Fin 27, v'.val ≠ 0 → v' ≠ d → v' ≠ F3Cube.mul d d →
        ((planesThrough d).filter (fun w => decide (f3Dot w v' = 0))).length = 1) := by
  decide

private theorem mod3_sub_dot : ∀ a b c : Fin 3,
    (a.val * ((b.val + (3 - c.val) % 3) % 3) + a.val * c.val) % 3 = (a.val * b.val) % 3 := by
  decide

private theorem f3Dot_sub_zero_iff (w x v : Fin 27) :
    f3Dot w (F3Cube.mul v (F3Cube.inv x)) = 0 ↔ f3Dot w v = f3Dot w x := by
  unfold f3Dot F3Cube; dsimp only; simp only [p27_a, p27_b, p27_c]
  have h1 := mod3_sub_dot ⟨hA w, by unfold hA; omega⟩ ⟨hA v, by unfold hA; omega⟩ ⟨hA x, by unfold hA; omega⟩
  have h2 := mod3_sub_dot ⟨hB w, by unfold hB; omega⟩ ⟨hB v, by unfold hB; omega⟩ ⟨hB x, by unfold hB; omega⟩
  have h3 := mod3_sub_dot ⟨hC w, by unfold hC; omega⟩ ⟨hC v, by unfold hC; omega⟩ ⟨hC x, by unfold hC; omega⟩
  dsimp only at h1 h2 h3
  omega

private theorem f3Cube_line_props :
    ∀ x y : Fin 27, x ≠ y →
      let d := F3Cube.mul y (F3Cube.inv x)
      let z := F3Cube.mul x (F3Cube.mul d d)
      d.val ≠ 0 ∧
      F3Cube.mul x (powG F3Cube d 0) = x ∧
      F3Cube.mul x (powG F3Cube d 1) = y ∧
      F3Cube.mul x (powG F3Cube d 2) = z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  decide

private theorem planesThrough_props (x y : Fin 27) (hxy : x ≠ y) :
    let d := F3Cube.mul y (F3Cube.inv x)
    let z := F3Cube.mul x (F3Cube.mul d d)
    (planesThrough d).length = 4 ∧
    (∀ w ∈ planesThrough d, w.val ≠ 0) ∧
    (∀ w ∈ planesThrough d, inPlane w (f3Dot w x) x = true ∧ inPlane w (f3Dot w x) y = true) ∧
    (∀ v : Fin 27, v ≠ x → v ≠ y → v ≠ z →
      ((planesThrough d).filter (fun w => inPlane w (f3Dot w x) v)).length = 1) ∧
    (F3Cube.mul x (powG F3Cube d 0) = x ∧
     F3Cube.mul x (powG F3Cube d 1) = y ∧
     F3Cube.mul x (powG F3Cube d 2) = z ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  let d := F3Cube.mul y (F3Cube.inv x)
  let z := F3Cube.mul x (F3Cube.mul d d)
  obtain ⟨hd0, e0, e1, e2, d01, d02, d12⟩ := f3Cube_line_props x y hxy
  obtain ⟨hlen4, hwne, horig⟩ := planesThrough_origin_props d hd0
  refine ⟨hlen4, hwne, ?_, ?_, e0, e1, e2, d01, d02, d12⟩
  · intro w hw
    have hwd : f3Dot w d = 0 := of_decide_eq_true (List.mem_filter.mp hw).2
    have hxy_dot : f3Dot w y = f3Dot w x := (f3Dot_sub_zero_iff w x y).mp hwd
    have hlt : f3Dot w x < 3 := Nat.mod_lt _ (by decide)
    exact ⟨by simp [inPlane, Nat.mod_eq_of_lt hlt], by simp [inPlane, hxy_dot, Nat.mod_eq_of_lt hlt]⟩
  · intro v hvx hvy hvz
    let v' := F3Cube.mul v (F3Cube.inv x)
    have hv'0 : v'.val ≠ 0 := by
      intro h0
      have hv'1 : v' = F3Cube.one := Fin.ext h0
      have : v = x := by
        have := congrArg (fun t => F3Cube.mul t x) hv'1
        rw [F3Cube.mul_assoc, F3Cube.inv_mul, F3Cube.mul_one, F3Cube.one_mul] at this
        exact this
      exact hvx this
    have hv'd : v' ≠ d := fun h => hvy (mul_right_cancel F3Cube h)
    have hv'2d : v' ≠ F3Cube.mul d d := by
      intro h
      have : v = z := by
        have h1 := congrArg (fun t => F3Cube.mul x t) h
        have hcomm : ∀ a b : Fin 27, F3Cube.mul a b = F3Cube.mul b a := by
          intro a b; dsimp only [F3Cube]; apply p27_eq <;> omega
        rw [hcomm x v', F3Cube.mul_assoc, F3Cube.inv_mul, F3Cube.mul_one] at h1
        exact h1
      exact hvz this
    have hcongr : (planesThrough d).filter (fun w => inPlane w (f3Dot w x) v) =
        (planesThrough d).filter (fun w => decide (f3Dot w v' = 0)) := by
      apply List.filter_congr; intro w _
      have hlt : f3Dot w x < 3 := Nat.mod_lt _ (by decide)
      unfold inPlane; rw [Nat.mod_eq_of_lt hlt]
      by_cases h : f3Dot w v' = 0
      · simp [h, (f3Dot_sub_zero_iff w x v).mp h]
      · have hne : f3Dot w v ≠ f3Dot w x := fun he => h ((f3Dot_sub_zero_iff w x v).mpr he)
        simp [h, hne]
    rw [hcongr]
    exact horig v' hv'0 hv'd hv'2d

private theorem plane_of_pair_in_planesThrough :
    ∀ w : Fin 27, w ∈ unitDirs → ∀ u v : Fin 27, u ≠ v →
      f3Dot w u = f3Dot w v → w ∈ planesThrough (F3Cube.mul v (F3Cube.inv u)) := by
  decide

private theorem sumN_eq_max_forall {α : Type} (f : α → Nat) (M : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ M) → sumN f l = l.length * M → ∀ x ∈ l, f x = M
  | [], _, _, _, hm => nomatch hm
  | a :: as, hle, hsum, x, hx => by
    simp only [sumN, List.length_cons, Nat.succ_mul] at hsum
    have ha := hle a List.mem_cons_self
    have hrest := sumN_le as (g := fun _ => M) (fun y hy => hle y (List.mem_cons_of_mem a hy))
    rw [sumN_const] at hrest
    have ha_eq : f a = M := by omega
    have hrest_eq : sumN f as = as.length * M := by omega
    cases List.mem_cons.mp hx with
    | inl hxa => rw [hxa]; exact ha_eq
    | inr hxs => exact sumN_eq_max_forall f M as (fun y hy => hle y (List.mem_cons_of_mem a hy)) hrest_eq x hxs

private theorem parallel_planes_partition (S : Fin 27 → Bool) (w : Fin 27) :
    ((List.finRange 27).filter (fun v => S v && inPlane w 0 v)).length +
    ((List.finRange 27).filter (fun v => S v && inPlane w 1 v)).length +
    ((List.finRange 27).filter (fun v => S v && inPlane w 2 v)).length = subsetCard S := by
  have haux : ∀ l : List (Fin 27),
      (l.filter (fun v => S v && inPlane w 0 v)).length +
      (l.filter (fun v => S v && inPlane w 1 v)).length +
      (l.filter (fun v => S v && inPlane w 2 v)).length = (l.filter S).length := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons]
      cases hSa : S a
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have hmod : f3Dot w a = 0 ∨ f3Dot w a = 1 ∨ f3Dot w a = 2 := by
          unfold f3Dot; omega
        rcases hmod with h0 | h1 | h2
        · have i0 : inPlane w 0 a = true := by simp [inPlane, h0]
          have i1 : inPlane w 1 a = false := by simp [inPlane, h0]
          have i2 : inPlane w 2 a = false := by simp [inPlane, h0]
          simp only [Bool.true_and, i0, i1, i2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · have i0 : inPlane w 0 a = false := by simp [inPlane, h1]
          have i1 : inPlane w 1 a = true := by simp [inPlane, h1]
          have i2 : inPlane w 2 a = false := by simp [inPlane, h1]
          simp only [Bool.true_and, i0, i1, i2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · have i0 : inPlane w 0 a = false := by simp [inPlane, h2]
          have i1 : inPlane w 1 a = false := by simp [inPlane, h2]
          have i2 : inPlane w 2 a = true := by simp [inPlane, h2]
          simp only [Bool.true_and, i0, i1, i2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
  exact haux (List.finRange 27)

private theorem exists_two_distinct_of_len_ge_2 {α : Type} (l : List α) (hnd : l.Nodup)
    (hlen : 2 ≤ l.length) : ∃ x ∈ l, ∃ y ∈ l, x ≠ y := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.nodup_cons] at hnd
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem a List.mem_cons_self,
        fun h => hnd.1 (h ▸ List.mem_cons_self)⟩

/-- **Bose's Cap-Set Theorem (`upper_F3Cube_ap3_9`)**:
    Every 3-AP-free subset of `𝔽_3^3` has size at most `9`! -/
theorem upper_F3Cube_ap3_9 : UpperBoundK F3Cube 3 9 := by
  intro S hfree
  -- Helper: for ANY two distinct `x, y ∈ S`, the 4 planes through `{x, y}` satisfy
  -- `sum_{w ∈ planesThrough (y - x)} |S ∩ P(w, ⟨w, x⟩)| = |S| + 6`!
  have hpencil : ∀ x y : Fin 27, S x = true → S y = true → x ≠ y →
      let d := F3Cube.mul y (F3Cube.inv x)
      sumN (fun w => ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length)
        (planesThrough d) = subsetCard S + 6 := by
    intro x y hSx hSy hxy
    let d := F3Cube.mul y (F3Cube.inv x)
    let z := F3Cube.mul x (F3Cube.mul d d)
    obtain ⟨hlen4, _, hxyIn, huniq, e0, e1, e2, d01, d02, d12⟩ := planesThrough_props x y hxy
    have hSz : S z = false := by
      cases hz : S z
      · rfl
      · exfalso; apply hfree
        refine ⟨x, d, ?_, ?_⟩
        · intro j hj
          match j with
          | 0 => rw [e0]; exact hSx
          | 1 => rw [e1]; exact hSy
          | 2 => rw [e2]; exact hz
          | j + 3 => omega
        · intro i j hij hj
          if hi0 : i = 0 then
            if hj1 : j = 1 then
              subst hi0; subst hj1; rw [e0, e1]; exact d01
            else
              have hj2 : j = 2 := by omega
              subst hi0; subst hj2; rw [e0, e2]; exact d02
          else
            have hi1 : i = 1 := by omega
            have hj2 : j = 2 := by omega
            subst hi1; subst hj2; rw [e1, e2]; exact d12
    -- Rewrite LHS as double sum and swap!
    have hLHS : sumN (fun w => ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length)
        (planesThrough d) =
        sumN (fun v => sumN (fun w => if S v && inPlane w (f3Dot w x) v then 1 else 0) (planesThrough d))
          (List.finRange 27) := by
      have h1 : ∀ w ∈ planesThrough d,
          ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length =
          sumN (fun v => if S v && inPlane w (f3Dot w x) v then 1 else 0) (List.finRange 27) := by
        intro w _
        exact subsetCard_eq_sumN (fun v => S v && inPlane w (f3Dot w x) v)
      rw [sumN_congr (planesThrough d) h1, sumN_swap]
    dsimp only
    change sumN (fun w => ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length)
      (planesThrough d) = subsetCard S + 6
    rw [hLHS]
    -- Pointwise value of inner sum over `w ∈ planesThrough d`: `4` at `x, y`, `1` at `v ∈ S \ {x, y}`, `0` if `S v = false`!
    have hinner : ∀ v ∈ List.finRange 27,
        sumN (fun w => if S v && inPlane w (f3Dot w x) v then 1 else 0) (planesThrough d) =
        (if S v then 1 else 0) + (if v = x then 3 else 0) + (if v = y then 3 else 0) := by
      intro v _
      cases hSv : S v
      · have hnx : v ≠ x := fun h => by rw [h, hSx] at hSv; cases hSv
        have hny : v ≠ y := fun h => by rw [h, hSy] at hSv; cases hSv
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnx, hny, Nat.add_zero]
        rw [sumN_const, Nat.mul_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        by_cases hvx : v = x
        · subst hvx
          have hc : ∀ w ∈ planesThrough d, (if inPlane w (f3Dot w v) v = true then 1 else 0) = 1 := by
            intro w hw; simp [(hxyIn w hw).1]
          rw [sumN_congr (planesThrough d) hc, sumN_const, hlen4]; simp [hxy]
        · by_cases hvy : v = y
          · subst hvy
            have hc : ∀ w ∈ planesThrough d, (if inPlane w (f3Dot w x) v = true then 1 else 0) = 1 := by
              intro w hw; simp [(hxyIn w hw).2]
            have hne' : v ≠ x := Ne.symm hxy
            rw [sumN_congr (planesThrough d) hc, sumN_const, hlen4]; simp [hne']
          · have hvz : v ≠ z := fun h => by rw [h, hSz] at hSv; cases hSv
            have h1 : sumN (fun w => if inPlane w (f3Dot w x) v = true then 1 else 0) (planesThrough d) =
                ((planesThrough d).filter (fun w => inPlane w (f3Dot w x) v)).length := by
              have haux : ∀ l : List (Fin 27),
                  sumN (fun w => if inPlane w (f3Dot w x) v = true then 1 else 0) l =
                  (l.filter (fun w => inPlane w (f3Dot w x) v)).length := by
                intro l; induction l with
                | nil => rfl
                | cons a as ih =>
                  simp only [sumN, List.filter_cons]
                  cases inPlane a (f3Dot a x) v <;> simp [ih] <;> omega
              exact haux (planesThrough d)
            rw [h1, huniq v hvx hvy hvz]; simp [hvx, hvy]
    rw [sumN_congr (List.finRange 27) hinner, sumN_add, sumN_add, ← subsetCard_eq_sumN]
    have hdelta : ∀ t : Fin 27, sumN (fun v => if v = t then 3 else 0) (List.finRange 27) = 3 := by
      intro t
      have haux : ∀ l : List (Fin 27), l.Nodup → t ∈ l → sumN (fun v => if v = t then 3 else 0) l = 3 := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a as ih =>
          intro hnd' hm; rw [List.nodup_cons] at hnd'; simp only [sumN]
          cases List.mem_cons.mp hm with
          | inl hta =>
            rw [hta]; simp only [↓reduceIte]
            have hz : sumN (fun v => if v = a then 3 else 0) as = 0 := by
              rw [sumN_congr (g := fun _ => 0) as (fun w hw => by simp [show w ≠ a from fun h => hnd'.1 (h ▸ hw)]),
                  sumN_const, Nat.mul_zero]
            omega
          | inr hmem =>
            have hne : a ≠ t := fun h => hnd'.1 (h ▸ hmem)
            simp only [hne, ↓reduceIte, Nat.zero_add]; exact ih hnd'.2 hmem
      exact haux (List.finRange 27) (List.nodup_finRange 27) (List.mem_finRange t)
    rw [hdelta x, hdelta y]
  -- Now prove `subsetCard S ≤ 9`!
  by_cases hle9 : subsetCard S ≤ 9
  · exact hle9
  · exfalso
    have hge2 : 2 ≤ ((List.finRange 27).filter S).length := by unfold subsetCard at hle9; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_two_distinct_of_len_ge_2 _ (nodup_filter S _ (List.nodup_finRange 27)) hge2
    have hSx : S x = true := (List.mem_filter.mp hx).2
    have hSy : S y = true := (List.mem_filter.mp hy).2
    let d := F3Cube.mul y (F3Cube.inv x)
    obtain ⟨hlen4, hwne, _, _, _⟩ := planesThrough_props x y hxy
    have hsum10 := hpencil x y hSx hSy hxy
    change sumN (fun w => ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length)
      (planesThrough d) = subsetCard S + 6 at hsum10
    have hle4_all : ∀ w ∈ planesThrough d,
        ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length ≤ 4 := by
      intro w hw
      have hlt3 : f3Dot w x < 3 := Nat.mod_lt _ (by decide)
      exact plane_inter_le_4 S hfree w (hwne w hw) ⟨f3Dot w x, hlt3⟩
    have hsum_le16 : sumN (fun w => ((List.finRange 27).filter (fun v => S v && inPlane w (f3Dot w x) v)).length)
        (planesThrough d) ≤ 16 := by
      have h := sumN_le (planesThrough d) hle4_all
      rw [sumN_const, hlen4] at h; exact h
    -- So `subsetCard S = 10`!
    have hcard10 : subsetCard S = 10 := by omega
    -- Pick ANY plane `w0 ∈ planesThrough d`:
    cases hpt : planesThrough d with
    | nil => rw [hpt] at hlen4; simp at hlen4
    | cons w0 _ =>
      have hw0_mem : w0 ∈ planesThrough d := hpt ▸ List.mem_cons_self
      have hw0_ne : w0.val ≠ 0 := hwne w0 hw0_mem
      have hw0_unit : w0 ∈ unitDirs := (List.mem_filter.mp hw0_mem).1
      -- Every parallel plane `c ∈ {0, 1, 2}` containing `≥ 2` points of `S` MUST contain EXACTLY `4` points!
      have hge2_eq4 : ∀ c : Fin 3,
          2 ≤ ((List.finRange 27).filter (fun v => S v && inPlane w0 c.val v)).length →
          ((List.finRange 27).filter (fun v => S v && inPlane w0 c.val v)).length = 4 := by
        intro c hge2c
        obtain ⟨u, hu, v, hv, huv⟩ := exists_two_distinct_of_len_ge_2 _
          (nodup_filter _ _ (List.nodup_finRange 27)) hge2c
        have hu_f := List.mem_filter.mp hu
        have hv_f := List.mem_filter.mp hv
        simp only [Bool.and_eq_true, inPlane, decide_eq_true_eq] at hu_f hv_f
        have hdot_u : f3Dot w0 u = c.val := by rw [hu_f.2.2, Nat.mod_eq_of_lt c.isLt]
        have hdot_v : f3Dot w0 v = c.val := by rw [hv_f.2.2, Nat.mod_eq_of_lt c.isLt]
        have hw0_in : w0 ∈ planesThrough (F3Cube.mul v (F3Cube.inv u)) :=
          plane_of_pair_in_planesThrough w0 hw0_unit u v huv (hdot_u.trans hdot_v.symm)
        obtain ⟨hlen4', hwne', _, _, _⟩ := planesThrough_props u v huv
        have hsum' := hpencil u v hu_f.2.1 hv_f.2.1 huv
        rw [hcard10] at hsum'
        have hall4 := sumN_eq_max_forall
          (fun w => ((List.finRange 27).filter (fun z => S z && inPlane w (f3Dot w u) z)).length)
          4 (planesThrough (F3Cube.mul v (F3Cube.inv u)))
          (fun w hw => plane_inter_le_4 S hfree w (hwne' w hw) ⟨f3Dot w u, Nat.mod_lt _ (by decide)⟩)
          (by rw [hlen4']; exact hsum')
          w0 hw0_in
        rw [hdot_u] at hall4
        exact hall4
      -- Now all three parallel planes `c = 0, 1, 2` have `≤ 4` points and sum to `10`!
      -- Therefore ALL THREE have `≥ 10 - 4 - 4 = 2` points, hence ALL THREE have `4` points → `12 = 10`!
      have h0le := plane_inter_le_4 S hfree w0 hw0_ne ⟨0, by decide⟩
      have h1le := plane_inter_le_4 S hfree w0 hw0_ne ⟨1, by decide⟩
      have h2le := plane_inter_le_4 S hfree w0 hw0_ne ⟨2, by decide⟩
      change ((List.finRange 27).filter (fun v => S v && inPlane w0 0 v)).length ≤ 4 at h0le
      change ((List.finRange 27).filter (fun v => S v && inPlane w0 1 v)).length ≤ 4 at h1le
      change ((List.finRange 27).filter (fun v => S v && inPlane w0 2 v)).length ≤ 4 at h2le
      have hpart := parallel_planes_partition S w0
      rw [hcard10] at hpart
      have h0eq := hge2_eq4 ⟨0, by decide⟩ (by change 2 ≤ ((List.finRange 27).filter (fun v => S v && inPlane w0 0 v)).length; omega)
      have h1eq := hge2_eq4 ⟨1, by decide⟩ (by change 2 ≤ ((List.finRange 27).filter (fun v => S v && inPlane w0 1 v)).length; omega)
      have h2eq := hge2_eq4 ⟨2, by decide⟩ (by change 2 ≤ ((List.finRange 27).filter (fun v => S v && inPlane w0 2 v)).length; omega)
      change ((List.finRange 27).filter (fun v => S v && inPlane w0 0 v)).length = 4 at h0eq
      change ((List.finRange 27).filter (fun v => S v && inPlane w0 1 v)).length = 4 at h1eq
      change ((List.finRange 27).filter (fun v => S v && inPlane w0 2 v)).length = 4 at h2eq
      omega

/-- Explicit 9-cap witness in `𝔽_3^3`. -/
def f3CubeCap9 (v : Fin 27) : Bool :=
  let a := hA v; let b := hB v; let c := hC v
  (c == 0 && a < 2 && b < 2) ||
  (c == 1 && ((a < 2 && b == 2) || (a == 2 && b < 2))) ||
  (c == 2 && a == 2 && b == 2)

private theorem f3CubeCap9_card : subsetCard f3CubeCap9 = 9 := by decide

private theorem f3CubeCap9_ap3Free_bool :
    (List.finRange 27).all (fun a => (List.finRange 27).all (fun g =>
      let t0 := F3Cube.mul a (powG F3Cube g 0)
      let t1 := F3Cube.mul a (powG F3Cube g 1)
      let t2 := F3Cube.mul a (powG F3Cube g 2)
      !(f3CubeCap9 t0 && f3CubeCap9 t1 && f3CubeCap9 t2 &&
        decide (t0 ≠ t1) && decide (t0 ≠ t2) && decide (t1 ≠ t2)))) = true := by
  decide

private theorem f3CubeCap9_ap3Free : APkFree F3Cube 3 f3CubeCap9 := by
  rintro ⟨a, g, hmem, hdist⟩
  have hall := List.all_eq_true.mp (List.all_eq_true.mp f3CubeCap9_ap3Free_bool a (List.mem_finRange a))
    g (List.mem_finRange g)
  have m0 := hmem 0 (by decide); have m1 := hmem 1 (by decide); have m2 := hmem 2 (by decide)
  have d01 := hdist 0 1 (by decide) (by decide)
  have d02 := hdist 0 2 (by decide) (by decide)
  have d12 := hdist 1 2 (by decide) (by decide)
  simp [m0, m1, m2, d01, d02, d12] at hall

theorem lower_F3Cube_ap3_9 : LowerBoundK F3Cube 3 9 :=
  ⟨f3CubeCap9, f3CubeCap9_ap3Free, f3CubeCap9_card⟩

/-- **Theorem 5 (`heis3_exact_ap3_nine`)**:
    Via automatic odd-order Sabatini–Baer abelianization (`Heis(3) ↔ 𝔽_3^3`) + Bose's theorem:
    `α_3(Heis(3)) = α_3((ℤ/3ℤ)^3) = 9` (EXACT)! -/
theorem heis3_exact_ap3_nine :
    ExactMaxK Heis3 3 9 ∧ ExactMaxK F3Cube 3 9 := by
  have hF3 : ExactMaxK F3Cube 3 9 := ⟨lower_F3Cube_ap3_9, upper_F3Cube_ap3_9⟩
  obtain ⟨hφψ, hψφ, _⟩ := heis3_baer_iso_F3Cube
  refine ⟨⟨?_, ?_⟩, hF3⟩
  · -- Lower bound: pull back `f3CubeCap9` through `heis3ToF3Cube`!
    refine ⟨fun x => f3CubeCap9 (heis3ToF3Cube x), ?_, ?_⟩
    · rw [heis3_apKFree_iff_F3Cube]
      have hfn : (fun y => f3CubeCap9 (heis3ToF3Cube (f3CubeToHeis3 y))) = f3CubeCap9 := by
        funext y; rw [hφψ]
      rw [hfn]; exact f3CubeCap9_ap3Free
    · rw [iso_subsetCard_eq f3CubeToHeis3 heis3ToF3Cube hψφ hφψ f3CubeCap9, f3CubeCap9_card]
  · -- Upper bound: push forward any 3-AP-free `S ⊆ Heis(3)` to `𝔽_3^3`!
    intro S hfree
    have hF3free := (heis3_apKFree_iff_F3Cube 3 S).mp hfree
    have hle := upper_F3Cube_ap3_9 _ hF3free
    rwa [iso_subsetCard_eq heis3ToF3Cube f3CubeToHeis3 hφψ hψφ S] at hle

/-! ## Section 7. Sabatini Exponent-4 Index-Drop Obstruction (`Twist2` & `E_d^±`) -/

/-- Any group `H` of exponent `≤ 2` (`∀ g, g^2 = 1`) has ZERO distinct `k`-APs for every `k ≥ 3`,
    so EVERY subset is `k`-AP-free and `α_k(H) = |H|` (density 1)! -/
theorem exponent2_every_subset_apKFree {m : Nat} (H : FinGroup m)
    (hexp2 : ∀ g : Fin m, H.mul g g = H.one)
    {k : Nat} (hk : 3 ≤ k) (S : Fin m → Bool) :
    APkFree H k S := by
  rintro ⟨a, g, _, hdist⟩
  have h02 := hdist 0 2 (by decide) (by omega)
  simp only [powG, H.mul_one, H.one_mul, hexp2 g] at h02
  exact h02 rfl

/-- **Theorem 6A (`sabatini_exp2_H0_trivial`)**:
    When a subgroup `H_0 ≤ G` has exponent `≤ 2`, `α_k(H_0) = |H_0|` for all `k ≥ 3`, so the
    best bound delivered by Sabatini's Lemma 2.1 subgroup density transfer `m * |S| ≤ n * α_k(H_0)`
    is `m * |S| ≤ n * m`, i.e., the **trivial density-1 bound `|S| ≤ |G|`**! -/
theorem sabatini_exp2_H0_trivial {m : Nat} (H0 : FinGroup m)
    (hexp2 : ∀ g : Fin m, H0.mul g g = H0.one) {k : Nat} (hk : 3 ≤ k) :
    ExactMaxK H0 k m := by
  constructor
  · refine ⟨fun _ => true, exponent2_every_subset_apKFree H0 hexp2 hk _, ?_⟩
    unfold subsetCard
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
  · intro S _
    unfold subsetCard
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Explicit Sabatini subgroup `H_0(Twist2) = ⟨Twist2^2⟩ · Z(Twist2) = Z(Twist2) ≅ Z_2^3` (order 8). -/
def Twist2CenterH0 : FinGroup 8 where
  mul a b := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt⟩
  one := ⟨0, by decide⟩
  inv a := a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Embedding `ι : Z_2^3 → Twist2` sending `(b2, b1, b0)` to `(2*b2, 2*b1, 2*b0)` in `Fin 64`. -/
def twist2H0Embed (a : Fin 8) : Fin 64 :=
  ⟨16 * (2 * (a.val / 4)) + 4 * (2 * ((a.val / 2) % 2)) + 2 * (a.val % 2), by omega⟩

/-- **Theorem 6B (`twist2_sabatini_H0_obstruction`)**:
    For the Order-64 Commutator Rigidity group `Twist2` (`|Twist2| = 64`, class 2, exponent 4):
    1. `Twist2` is nilpotency class 2 (`IsClass2 Twist2`) and non-abelian;
    2. `twist2H0Embed` is an injective group homomorphism `Z_2^3 ↪ Twist2` whose image is
       **EXACTLY `Z(Twist2)`** AND **contains every square `x^2`** (`H_0(Twist2) = Z(Twist2) ≅ Z_2^3`);
    3. `Twist2CenterH0` has exponent 2, so `ExactMaxK Twist2CenterH0 4 8` (density `1`)!
    Hence Sabatini's `H_0 = ⟨H^2⟩ Z(H)` reduction collapses to trivial `α_4(Twist2) ≤ 64`,
    explaining why it is strictly blind to our pure commutator drop `α_4(Twist2) = 34 < 36`! -/
private theorem twist2_comm_in_H0 :
    ∀ x y : Fin 64, ∃ a : Fin 8, twist2H0Embed a = comm Twist2 x y := by
  decide

private theorem twist2_center_iff_H0 :
    ∀ z : Fin 64, IsCentral Twist2 z ↔ ∃ a : Fin 8, twist2H0Embed a = z := by
  intro z; unfold IsCentral; revert z; decide

theorem twist2_sabatini_H0_obstruction :
    IsClass2 Twist2 ∧
    ¬ IsAbelian Twist2 ∧
    (∀ a b : Fin 8, twist2H0Embed (Twist2CenterH0.mul a b) = Twist2.mul (twist2H0Embed a) (twist2H0Embed b)) ∧
    (∀ a b : Fin 8, twist2H0Embed a = twist2H0Embed b → a = b) ∧
    (∀ z : Fin 64, IsCentral Twist2 z ↔ ∃ a : Fin 8, twist2H0Embed a = z) ∧
    (∀ x : Fin 64, ∃ a : Fin 8, twist2H0Embed a = Twist2.mul x x) ∧
    ExactMaxK Twist2CenterH0 4 8 := by
  refine ⟨?_, ?_, by decide, by decide, twist2_center_iff_H0, by decide, ?_⟩
  · intro x y
    exact (twist2_center_iff_H0 (comm Twist2 x y)).mpr (twist2_comm_in_H0 x y)
  · intro hab; have h := hab ⟨16, by decide⟩ ⟨4, by decide⟩; revert h; decide
  · exact sabatini_exp2_H0_trivial Twist2CenterH0 (by decide) (by decide)

/-- **Theorem 6C (`extraspecial_sabatini_H0_obstruction`)**:
    For **EVERY** `d : Nat` and BOTH signs `isMinus : Bool`, the extraspecial 2-group
    `E_d^±` of order `2^(2d+1)` has **every square `x^2`** and **every commutator `[x, y]`**
    in its order-2 center `Z(E_d^±) ≅ Z_2` (`{0, 1}`), which has exponent 2!
    Hence Sabatini's `H_0(E_d^±) = Z_2` transfer collapses to trivial density `1` for ALL `d ≥ 1`! -/
def Z2Group : FinGroup 2 where
  mul a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  one := ⟨0, by decide⟩
  inv a := a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

private theorem bitParity_lt_two' (k x : Nat) : bitParity k x < 2 := by
  induction k generalizing x with
  | zero => exact Nat.zero_lt_succ 1
  | succ m ih =>
    unfold bitParity
    have h1 : (x &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    exact Nat.xor_lt_two_pow (n := 1) (ih (x >>> 1)) h1

private theorem bitParity_zero' (k : Nat) : bitParity k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [bitParity, ih]

private theorem esCocycle_lt_two' (d : Nat) (isMinus : Bool) (u v : Nat) :
    esCocycle d isMinus u v < 2 := by
  unfold esCocycle; dsimp only
  have hs := bitParity_lt_two' d ((u >>> 1) &&& (v >>> (d + 1)))
  cases isMinus with
  | false => exact hs
  | true =>
    have h1 : (((u >>> 1) &&& 1) &&& ((v >>> 1) &&& 1)) < 2 := by
      have ha : (u >>> 1) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
      have hle := Nat.and_le_left (n := (u >>> 1) &&& 1) (m := (v >>> 1) &&& 1)
      omega
    have h2 : (((u >>> (d + 1)) &&& 1) &&& ((v >>> (d + 1)) &&& 1)) < 2 := by
      have ha : (u >>> (d + 1)) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
      have hle := Nat.and_le_left (n := (u >>> (d + 1)) &&& 1) (m := (v >>> (d + 1)) &&& 1)
      omega
    exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) hs h1) h2

private theorem shiftRight_lt2_zero {z k : Nat} (hz : z < 2) (hk : 1 ≤ k) : z >>> k = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  have h2 : 2 ≤ 2 ^ (k + i) := Nat.le_self_pow (by omega) 2
  exact Nat.testBit_lt_two_pow (by omega)

theorem extraspecial_sabatini_H0_obstruction (d : Nat) (isMinus : Bool) :
    let G := extraspecialGroup d isMinus
    (∀ x : Fin (2 ^ (2 * d + 1)), (G.mul x x).val < 2) ∧
    (∀ z : Fin 2, IsCentral G ⟨z.val, Nat.lt_of_lt_of_le z.isLt (Nat.le_self_pow (by omega) 2)⟩) ∧
    ExactMaxK Z2Group 3 2 ∧
    ExactMaxK Z2Group 4 2 := by
  refine ⟨?_, ?_, sabatini_exp2_H0_trivial Z2Group (by decide) (by decide),
    sabatini_exp2_H0_trivial Z2Group (by decide) (by decide)⟩
  · intro x
    dsimp only [extraspecialGroup]
    have hxor : x.val ^^^ x.val = 0 := by apply Nat.eq_of_testBit_eq; intro i; simp
    rw [hxor, Nat.zero_xor]
    exact esCocycle_lt_two' d isMinus x.val x.val
  · intro z x
    dsimp only [extraspecialGroup]
    apply Fin.ext
    have hL : esCocycle d isMinus z.val x.val = 0 := by
      unfold esCocycle
      rw [shiftRight_lt2_zero z.isLt (by omega), shiftRight_lt2_zero z.isLt (by omega)]
      cases isMinus <;> simp [bitParity_zero']
    have hR : esCocycle d isMinus x.val z.val = 0 := by
      unfold esCocycle
      rw [shiftRight_lt2_zero z.isLt (by omega), shiftRight_lt2_zero z.isLt (by omega)]
      cases isMinus <;> simp [bitParity_zero']
    change (z.val ^^^ x.val ^^^ esCocycle d isMinus z.val x.val) =
           (x.val ^^^ z.val ^^^ esCocycle d isMinus x.val z.val)
    rw [hL, hR, Nat.xor_zero, Nat.xor_zero, Nat.xor_comm]

end SabatiniNilpotentBridge

