import Order64Abelian

/-!
# Sabatini (2026) Even-Order Class-2 Nilpotent Baer Abelianization & Subgroup Density Transfer

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(standard Lean 4.35.0 axioms `[propext, Classical.choice, Quot.sound]`, zero custom axioms!)
Lean 4.35.0 formalization of **Link 4** of the Algebraic & Polynomial Obstruction Chain,
formalizing the algebraic core of **Luca Sabatini (Nov 10, 2026, `arXiv:2611.14464v1`, External Track 6)**:

1. **General `k`-AP Subgroup Density Transfer (`subgroup_density_transfer`, `subgroup_upper_bound_transfer`):**
   For ANY finite group `G` (`FinGroup n`), ANY subgroup embedding `emb : SubgroupEmb H G` (`H : FinGroup m`),
   ANY progression length `k`, and ANY `k`-AP-free subset `S ⊆ G`:
     `∃ g : Fin n, KAPFree H k (fun h => S (G.mul g (emb.embed h))) ∧ m * subsetCard S ≤ n * subsetCard (...)`
   Hence `r_k(G) / |G| ≤ r_k(H) / |H|` via exact double counting (zero coset-representative choice!).

2. **Exact Class-2 Nilpotent Commutator Calculus (`IsClass2Nilpotent G`):**
   Proves bimultiplicativity `[x, y*z] = [x, y]*[x, z]`, `[x*y, z] = [x, z]*[y, z]`,
   skew-symmetry `[x, y]⁻¹ = [y, x]`, and the square-product law `u^2 * v^2 = (u*v)^2 * [u, v]`.

3. **Sabatini Even-Order Baer Abelianization on `H_0 = G^2 Z(G)` (`sabatini_baer_hasKAP_iff`):**
   On ANY finite class-2 nilpotent group `G` (EVEN or ODD order!), let `H_0 = G^2 Z(G)` be the
   computably listed subgroup of elements `u^2 * z` (`z ∈ Z(G)`).
   We construct:
   - the canonical alternating bimultiplicative central 2-cocycle `β(u^2 z, v^2 t) = [u, v]^2`
     (proved 100% independent of root choice `(u, v)`!),
   - the **ABELIAN** group `H0_baer = (H_0, ⊕)` with `a ⊕ b := a * b * β(a, b)⁻¹`,
   - the EXACT progression identity `a ⊕ d^{⊕ j} = a * (d * β(a, d)⁻¹)^j` for EVERY `j : Nat`,
   yielding **`HasKAP H0_mul k S ↔ HasKAP H0_baer k S`** for **EVERY `k : Nat`** and **EVERY `S`**!

4. **Combined Sabatini Transfer & Odd-Order Zero-Loss Corollary:**
   - `sabatini_class2_abelian_density_transfer`: For ANY class-2 nilpotent group `G`, any `k`-AP
     upper bound `M` on the ABELIAN Baer group `H0_baer` transfers directly to `|H_0| * |S| ≤ |G| * M`!
   - `odd_class2_full_baer_exactMax_iff`: When every element of `G` has a square root (in particular
     every odd-order class-2 nilpotent group such as `H_p` for odd prime `p`), `H_0 = G` and
     `(G, ·)` has **IDENTICAL** `k`-AP-free subsets to the abelian Baer group `(G, ⊕)` for EVERY `k`!

5. **Concrete Algebraic & Kernel-Checked Instantiations + Negative Tamper Control:**
   - `H_3` (Heisenberg group over `F_3`, order `27`): non-abelian, class-2 nilpotent, odd-order
     (`∀ x, ∃ u, u^2 = x`), exact zero-loss Baer abelianization for ALL `k`!
   - `H_4` (Heisenberg group over `Z_4`, order `64`, imported directly from `Order64Abelian.H4`):
     non-abelian, class-2 nilpotent, `|H_4^2 Z(H_4)| = 16`, explicit abelian Baer subgroup of order `16`!
   - `S_3` (symmetric group of order `6`): proved `¬ IsClass2Nilpotent S3` (negative tamper control!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SabatiniEvenBaerTransfer

open Order64Abelian

/-! ## Section 1. General Group Arithmetic & `k`-AP Definitions -/

/-- Right-iterated power `d^j` in a finite group `G`. -/
def powG {n : Nat} (G : FinGroup n) (d : Fin n) : Nat → Fin n
  | 0 => G.one
  | j + 1 => G.mul (powG G d j) d

/-- General `k`-distinct-term right arithmetic progression `{a, a*d, ..., a*d^{k-1}}` in `G`. -/
def HasKAP {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∃ a d : Fin n,
    (∀ i j : Nat, i < j → j < k → G.mul a (powG G d i) ≠ G.mul a (powG G d j)) ∧
    (∀ j : Nat, j < k → S (G.mul a (powG G d j)) = true)

/-- A subset `S` of `G` is `k`-distinct-AP-free. -/
def KAPFree {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ¬ HasKAP G k S

/-- Upper bound `r_k(G) ≤ M`. -/
def KAPUpperBound {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∀ S : Fin n → Bool, KAPFree G k S → subsetCard S ≤ M

/-- Lower bound `r_k(G) ≥ M`. -/
def KAPLowerBound {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∃ S : Fin n → Bool, KAPFree G k S ∧ subsetCard S = M

/-- Exact maximum `r_k(G) = M`. -/
def KAPExactMax {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  KAPLowerBound G k M ∧ KAPUpperBound G k M

/-- Fidelity bridge: at `k = 4`, `HasKAP G 4 S` is logically equivalent to `Order64Abelian.FinGroup.Has4AP`. -/
theorem hasKAP_4_iff_has4AP {n : Nat} (G : FinGroup n) (S : Fin n → Bool) :
    HasKAP G 4 S ↔ G.Has4AP S := by
  have hterm0 : ∀ a d : Fin n, G.mul a (powG G d 0) = a := fun a d => G.mul_one a
  have hterm1 : ∀ a d : Fin n, G.mul a (powG G d 1) = G.mul a d := fun a d => by
    simp only [powG, G.one_mul]
  have hterm2 : ∀ a d : Fin n, G.mul a (powG G d 2) = G.mul (G.mul a d) d := fun a d => by
    simp only [powG, G.one_mul, G.mul_assoc]
  have hterm3 : ∀ a d : Fin n, G.mul a (powG G d 3) = G.mul (G.mul (G.mul a d) d) d := fun a d => by
    simp only [powG, G.one_mul, G.mul_assoc]
  constructor
  · rintro ⟨a, d, hdist, hmem⟩
    refine ⟨a, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hmem 0 (by decide); rwa [hterm0] at this
    · have := hmem 1 (by decide); rwa [hterm1] at this
    · have := hmem 2 (by decide); rwa [hterm2] at this
    · have := hmem 3 (by decide); rwa [hterm3] at this
    · have := hdist 0 1 (by decide) (by decide); rwa [hterm0, hterm1] at this
    · have := hdist 0 2 (by decide) (by decide); rwa [hterm0, hterm2] at this
    · have := hdist 0 3 (by decide) (by decide); rwa [hterm0, hterm3] at this
    · have := hdist 1 2 (by decide) (by decide); rwa [hterm1, hterm2] at this
    · have := hdist 1 3 (by decide) (by decide); rwa [hterm1, hterm3] at this
    · have := hdist 2 3 (by decide) (by decide); rwa [hterm2, hterm3] at this
  · rintro ⟨a, d, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    refine ⟨a, d, ?_, ?_⟩
    · intro i j hij hjk
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · rw [hterm0, hterm1]; exact d01
      · rw [hterm0, hterm2]; exact d02
      · rw [hterm0, hterm3]; exact d03
      · omega
      · rw [hterm1, hterm2]; exact d12
      · rw [hterm1, hterm3]; exact d13
      · omega
      · omega
      · rw [hterm2, hterm3]; exact d23
    · intro j hj
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj4 with rfl | rfl | rfl | rfl
      · rw [hterm0]; exact m0
      · rw [hterm1]; exact m1
      · rw [hterm2]; exact m2
      · rw [hterm3]; exact m3

section GroupBasics

variable {n : Nat} (G : FinGroup n)

theorem mul_right_cancel {a b c : Fin n} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_unique {a b : Fin n} (h : G.mul a b = G.one) : G.inv a = b := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h1
  exact h1.symm

theorem inv_one : G.inv G.one = G.one :=
  inv_unique G (G.one_mul G.one)

theorem inv_inv (a : Fin n) : G.inv (G.inv a) = a :=
  inv_unique G (G.inv_mul a)

theorem inv_mul_rev (a b : Fin n) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a), G.mul_inv, G.one_mul, G.mul_inv]

theorem powG_one (k : Nat) : powG G G.one k = G.one := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [powG, ih, G.mul_one]

theorem powG_add (d : Fin n) (j k : Nat) :
    powG G d (j + k) = G.mul (powG G d j) (powG G d k) := by
  induction k with
  | zero => simp [powG, G.mul_one]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [powG, ih, G.mul_assoc]

theorem powG_comm_mul (d z : Fin n) (hz : G.mul z d = G.mul d z) :
    ∀ k : Nat, powG G (G.mul d z) k = G.mul (powG G d k) (powG G z k) := by
  intro k; induction k with
  | zero => simp [powG, G.one_mul]
  | succ m ih =>
    have hzp : ∀ r : Nat, G.mul (powG G z r) d = G.mul d (powG G z r) := by
      intro r; induction r with
      | zero => simp [powG, G.one_mul, G.mul_one]
      | succ s ihs =>
        simp only [powG, hz, ← G.mul_assoc (powG G z s) d z, ihs, G.mul_assoc]
    simp only [powG, ih]
    rw [G.mul_assoc, ← G.mul_assoc (powG G z m) d z, hzp m, G.mul_assoc, ← G.mul_assoc (powG G d m) d]

end GroupBasics

/-! ## Section 2. General `k`-AP Subgroup Density Transfer (Double-Counting, Zero Choice) -/

/-- Explicit injective subgroup embedding `H ↪ G`. -/
structure SubgroupEmb {m n : Nat} (H : FinGroup m) (G : FinGroup n) where
  embed : Fin m → Fin n
  embed_inj : ∀ x y : Fin m, embed x = embed y → x = y
  embed_mul : ∀ x y : Fin m, embed (H.mul x y) = G.mul (embed x) (embed y)

theorem SubgroupEmb.embed_one {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (emb : SubgroupEmb H G) : emb.embed H.one = G.one := by
  have h : G.mul (emb.embed H.one) (emb.embed H.one) = G.mul (emb.embed H.one) G.one := by
    rw [← emb.embed_mul, H.one_mul, G.mul_one]
  exact G.mul_left_cancel h

theorem SubgroupEmb.embed_pow {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (emb : SubgroupEmb H G) (d : Fin m) :
    ∀ k : Nat, emb.embed (powG H d k) = powG G (emb.embed d) k
  | 0 => emb.embed_one
  | k + 1 => by simp only [powG, emb.embed_mul, emb.embed_pow d k]

private def sumNatS {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNatS f xs

private theorem sumNatS_add {α : Type} (f g : α → Nat) (l : List α) :
    sumNatS (fun x => f x + g x) l = sumNatS f l + sumNatS g l := by
  induction l with
  | nil => simp [sumNatS]
  | cons a as ih => simp only [sumNatS, ih]; omega

private theorem sumNatS_const {α : Type} (c : Nat) (l : List α) :
    sumNatS (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [sumNatS]
  | cons _ as ih => simp only [sumNatS, List.length_cons, Nat.succ_mul, ih]; omega

private theorem sumNatS_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Nat) :
    sumNatS (fun x => sumNatS (fun y => F x y) l2) l1 =
    sumNatS (fun y => sumNatS (fun x => F x y) l1) l2 := by
  induction l1 with
  | nil =>
    have hz : ∀ ls : List β, sumNatS (fun _ => 0) ls = 0 := by
      intro ls; induction ls with | nil => rfl | cons _ _ ih => simp [sumNatS, ih]
    simp only [sumNatS, hz]
  | cons a as ih =>
    simp only [sumNatS, ih, ← sumNatS_add]

private theorem sumNatS_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumNatS f l = sumNatS g l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNatS, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem sumNatS_filter_eq {α : Type} (l : List α) (P : α → Bool) :
    sumNatS (fun x => if P x then 1 else 0) l = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNatS, List.filter_cons]
    cases P a <;> simp [ih] <;> omega

private theorem nodup_map_inj_s {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

private theorem exists_ge_avg_list {α : Type} (l : List α) (f : α → Nat) (T : Nat)
    (hne : l ≠ []) (hsum : T ≤ sumNatS f l) :
    ∃ x ∈ l, T ≤ l.length * f x := by
  induction l generalizing T with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [sumNatS, Nat.add_zero] at hsum
      exact ⟨a, List.mem_cons_self .., by simp; omega⟩
    | cons b bs =>
      if ha : T ≤ (a :: b :: bs).length * f a then
        exact ⟨a, List.mem_cons_self .., ha⟩
      else
        obtain ⟨x, hx, hx_ge⟩ := ih (sumNatS f (b :: bs)) (by simp) (Nat.le_refl _)
        refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        simp only [List.length_cons, sumNatS] at ha hsum hx_ge ⊢
        have h1 : (bs.length + 1) * f a + f a < T := by
          rw [Nat.add_mul, Nat.one_mul] at ha; omega
        have h2 : (bs.length + 1) * f a < (bs.length + 1) * f x := by omega
        have h3 : f a < f x := by
          by_cases hle : f x ≤ f a
          · have := Nat.mul_le_mul_left (bs.length + 1) hle; omega
          · omega
        have h4 : (bs.length + 1 + 1) * f x = (bs.length + 1) * f x + f x := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **THEOREM 1 (Exact `k`-AP Subgroup Density Transfer)**:
    For ANY finite group `G` (`FinGroup n`), ANY subgroup `H ↪ G` (`FinGroup m`), ANY `k`,
    and ANY `k`-AP-free subset `S ⊆ G`, there exists a left coset shift `g ∈ G` whose
    pulled-back slice `S_g(h) := S(g * ι h)` is `k`-AP-free in `H` AND satisfies
      `m * |S| ≤ n * |S_g|`! -/
theorem subgroup_density_transfer {m n : Nat} (H : FinGroup m) (G : FinGroup n)
    (emb : SubgroupEmb H G) (k : Nat) (S : Fin n → Bool) (hfree : KAPFree G k S) :
    ∃ g : Fin n,
      KAPFree H k (fun h => S (G.mul g (emb.embed h))) ∧
      m * subsetCard S ≤ n * subsetCard (fun h => S (G.mul g (emb.embed h))) := by
  have hn_pos : 0 < n := Fin.pos G.one
  have hdouble :
      sumNatS (fun g => subsetCard (fun h => S (G.mul g (emb.embed h)))) (List.finRange n) =
      m * subsetCard S := by
    have h1 : sumNatS (fun g => subsetCard (fun h => S (G.mul g (emb.embed h)))) (List.finRange n) =
        sumNatS (fun g => sumNatS (fun h => if S (G.mul g (emb.embed h)) then 1 else 0) (List.finRange m)) (List.finRange n) := by
      apply sumNatS_congr; intro g _
      exact (sumNatS_filter_eq (List.finRange m) (fun h => S (G.mul g (emb.embed h)))).symm
    rw [h1, sumNatS_swap]
    have hinner : ∀ h ∈ List.finRange m,
        sumNatS (fun g => if S (G.mul g (emb.embed h)) then 1 else 0) (List.finRange n) = subsetCard S := by
      intro h _
      rw [sumNatS_filter_eq]
      let f : Fin n → Fin n := fun g => G.mul g (emb.embed h)
      have hnd : ((List.finRange n).map f).Nodup :=
        nodup_map_inj_s (fun _ _ heq => mul_right_cancel G heq) (List.nodup_finRange n)
      have hperm : ((List.finRange n).map f).Perm (List.finRange n) :=
        (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun y =>
          ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr
            ⟨G.mul y (G.inv (emb.embed h)), List.mem_finRange _,
              by dsimp only [f]; rw [G.mul_assoc, G.inv_mul, G.mul_one]⟩⟩
      have hlen := (hperm.filter S).length_eq
      rw [List.filter_map, List.length_map] at hlen
      exact hlen
    rw [sumNatS_congr hinner, sumNatS_const, List.length_finRange]
  have hne_fin : List.finRange n ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this; omega
  obtain ⟨g, _, hg_ge⟩ :=
    exists_ge_avg_list (List.finRange n)
      (fun g => subsetCard (fun h => S (G.mul g (emb.embed h))))
      (m * subsetCard S) hne_fin (by rw [hdouble]; exact Nat.le_refl _)
  rw [List.length_finRange] at hg_ge
  refine ⟨g, ?_, hg_ge⟩
  rintro ⟨a, d, hdist, hmem⟩
  apply hfree
  refine ⟨G.mul g (emb.embed a), emb.embed d, ?_, ?_⟩
  · intro i j hij hjk heq
    have hi : G.mul (G.mul g (emb.embed a)) (powG G (emb.embed d) i) =
              G.mul g (emb.embed (H.mul a (powG H d i))) := by
      rw [G.mul_assoc, emb.embed_mul, emb.embed_pow]
    have hj : G.mul (G.mul g (emb.embed a)) (powG G (emb.embed d) j) =
              G.mul g (emb.embed (H.mul a (powG H d j))) := by
      rw [G.mul_assoc, emb.embed_mul, emb.embed_pow]
    rw [hi, hj] at heq
    exact hdist i j hij hjk (emb.embed_inj _ _ (G.mul_left_cancel heq))
  · intro j hj
    have hterm : G.mul (G.mul g (emb.embed a)) (powG G (emb.embed d) j) =
                 G.mul g (emb.embed (H.mul a (powG H d j))) := by
      rw [G.mul_assoc, emb.embed_mul, emb.embed_pow]
    rw [hterm]
    exact hmem j hj

/-- **COROLLARY 1 (`r_k(G)/|G| ≤ r_k(H)/|H|`)**:
    Any `k`-AP upper bound `M` on subgroup `H` transfers directly to `G`:
    `m * |S| ≤ n * M` for every `k`-AP-free `S ⊆ G`! -/
theorem subgroup_upper_bound_transfer {m n : Nat} (H : FinGroup m) (G : FinGroup n)
    (emb : SubgroupEmb H G) (k M : Nat) (hH : KAPUpperBound H k M) :
    ∀ S : Fin n → Bool, KAPFree G k S → m * subsetCard S ≤ n * M := by
  intro S hfree
  obtain ⟨g, hfg, hge⟩ := subgroup_density_transfer H G emb k S hfree
  have hle := hH _ hfg
  exact Nat.le_trans hge (Nat.mul_le_mul_left n hle)

/-! ## Section 3. Class-2 Nilpotent Commutator Calculus -/

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹`. -/
def comm {n : Nat} (G : FinGroup n) (x y : Fin n) : Fin n :=
  G.mul (G.mul (G.mul x y) (G.inv x)) (G.inv y)

/-- `z` lies in the center `Z(G)`. -/
def IsCentral {n : Nat} (G : FinGroup n) (z : Fin n) : Prop :=
  ∀ w : Fin n, G.mul z w = G.mul w z

/-- Computable Boolean center test `isCentralB G z = true ↔ IsCentral G z`. -/
def isCentralB {n : Nat} (G : FinGroup n) (z : Fin n) : Bool :=
  (List.finRange n).all fun w => G.mul z w == G.mul w z

theorem isCentralB_iff {n : Nat} (G : FinGroup n) (z : Fin n) :
    isCentralB G z = true ↔ IsCentral G z := by
  unfold isCentralB IsCentral
  constructor
  · intro h w
    have := List.all_eq_true.mp h w (List.mem_finRange w)
    exact beq_iff_eq.mp this
  · intro h
    rw [List.all_eq_true]
    intro w _
    exact beq_iff_eq.mpr (h w)

/-- `G` is class-2 nilpotent (`[G, G] ⊆ Z(G)`, i.e. every commutator is central). -/
def IsClass2Nilpotent {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, IsCentral G (comm G x y)

/-- `G` is abelian (`∀ x y, x * y = y * x`). -/
def IsAbelian {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, G.mul x y = G.mul y x

section Class2Algebra

variable {n : Nat} (G : FinGroup n)

theorem central_one : IsCentral G G.one := fun w => by rw [G.one_mul, G.mul_one]

theorem central_mul {z1 z2 : Fin n} (h1 : IsCentral G z1) (h2 : IsCentral G z2) :
    IsCentral G (G.mul z1 z2) := fun w => by
  rw [G.mul_assoc, h2 w, ← G.mul_assoc, h1 w, G.mul_assoc]

theorem central_inv {z : Fin n} (hz : IsCentral G z) : IsCentral G (G.inv z) := fun w => by
  have h1 : G.mul z (G.mul (G.inv z) w) = G.mul z (G.mul w (G.inv z)) := by
    rw [← G.mul_assoc, G.mul_inv, G.one_mul, ← G.mul_assoc, hz w, G.mul_assoc, G.mul_inv, G.mul_one]
  exact G.mul_left_cancel h1

theorem comm_mul_yx (x y : Fin n) : G.mul (comm G x y) (G.mul y x) = G.mul x y := by
  unfold comm
  rw [G.mul_assoc, ← G.mul_assoc (G.inv y) y x, G.inv_mul, G.one_mul,
      G.mul_assoc, G.inv_mul, G.mul_one]

theorem mul_eq_swap_comm (hc2 : IsClass2Nilpotent G) (x y : Fin n) :
    G.mul x y = G.mul (G.mul y x) (comm G x y) := by
  rw [← hc2 x y (G.mul y x), comm_mul_yx]

theorem comm_self (x : Fin n) : comm G x x = G.one := by
  unfold comm
  rw [G.mul_assoc x x (G.inv x), G.mul_inv, G.mul_one, G.mul_inv]

theorem comm_central_left {z : Fin n} (hz : IsCentral G z) (y : Fin n) : comm G z y = G.one := by
  unfold comm
  rw [hz y, G.mul_assoc y z (G.inv z), G.mul_inv, G.mul_one, G.mul_inv]

theorem comm_central_right {z : Fin n} (hz : IsCentral G z) (x : Fin n) : comm G x z = G.one := by
  unfold comm
  rw [← hz x, G.mul_assoc z x (G.inv x), G.mul_inv, G.mul_one, G.mul_inv]

theorem comm_inv_swap (x y : Fin n) :
    G.inv (comm G x y) = comm G y x := by
  apply inv_unique G
  apply mul_right_cancel G (c := G.mul x y)
  rw [G.one_mul, G.mul_assoc, comm_mul_yx G y x, comm_mul_yx G x y]

theorem comm_mul_right (hc2 : IsClass2Nilpotent G) (x y z : Fin n) :
    comm G x (G.mul y z) = G.mul (comm G x y) (comm G x z) := by
  apply mul_right_cancel G (c := G.mul (G.mul y z) x)
  rw [comm_mul_yx G x (G.mul y z)]
  have h1 : G.mul x (G.mul y z) = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x y) (comm G x z)) := by
    calc G.mul x (G.mul y z)
        = G.mul (G.mul x y) z := (G.mul_assoc x y z).symm
      _ = G.mul (G.mul (G.mul y x) (comm G x y)) z := by rw [mul_eq_swap_comm G hc2 x y]
      _ = G.mul (G.mul (G.mul y x) z) (comm G x y) := by
            rw [G.mul_assoc, hc2 x y z, ← G.mul_assoc]
      _ = G.mul (G.mul y (G.mul x z)) (comm G x y) := by rw [G.mul_assoc y x z]
      _ = G.mul (G.mul y (G.mul (G.mul z x) (comm G x z))) (comm G x y) := by
            rw [mul_eq_swap_comm G hc2 x z]
      _ = G.mul (G.mul (G.mul (G.mul y z) x) (comm G x z)) (comm G x y) := by
            rw [← G.mul_assoc y (G.mul z x) (comm G x z), ← G.mul_assoc y z x]
      _ = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x z) (comm G x y)) := G.mul_assoc _ _ _
      _ = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x y) (comm G x z)) := by
            rw [hc2 x z (comm G x y)]
  rw [h1, central_mul G (hc2 x y) (hc2 x z)]

theorem comm_mul_left (hc2 : IsClass2Nilpotent G) (x y z : Fin n) :
    comm G (G.mul x y) z = G.mul (comm G x z) (comm G y z) := by
  have h1 : G.inv (comm G z (G.mul x y)) = G.inv (G.mul (comm G z x) (comm G z y)) :=
    congrArg G.inv (comm_mul_right G hc2 z x y)
  rw [comm_inv_swap G z (G.mul x y), inv_mul_rev G,
      comm_inv_swap G z y, comm_inv_swap G z x, hc2 y z (comm G x z)] at h1
  exact h1

theorem comm_inv_right (hc2 : IsClass2Nilpotent G) (x y : Fin n) :
    comm G x (G.inv y) = G.inv (comm G x y) := by
  have h : G.mul (comm G x y) (comm G x (G.inv y)) = G.one := by
    rw [← comm_mul_right G hc2 x y (G.inv y), G.mul_inv, comm_central_right G (central_one G)]
  exact (inv_unique G h).symm

theorem comm_inv_left (hc2 : IsClass2Nilpotent G) (x y : Fin n) :
    comm G (G.inv x) y = G.inv (comm G x y) := by
  have h : G.mul (comm G x y) (comm G (G.inv x) y) = G.one := by
    rw [← comm_mul_left G hc2 x (G.inv x) y, G.mul_inv, comm_central_left G (central_one G)]
  exact (inv_unique G h).symm

/-- Exact class-2 square-product identity: `(u * v)^2 = u^2 * v^2 * [v, u]`. -/
theorem sq_mul_eq (hc2 : IsClass2Nilpotent G) (u v : Fin n) :
    G.mul (G.mul u v) (G.mul u v) = G.mul (G.mul (G.mul u u) (G.mul v v)) (comm G v u) := by
  calc G.mul (G.mul u v) (G.mul u v)
      = G.mul u (G.mul (G.mul v u) v) := by rw [G.mul_assoc, G.mul_assoc]
    _ = G.mul u (G.mul (G.mul (G.mul u v) (comm G v u)) v) := by rw [mul_eq_swap_comm G hc2 v u]
    _ = G.mul u (G.mul (G.mul (G.mul u v) v) (comm G v u)) := by
          congr 1; rw [G.mul_assoc (G.mul u v) (comm G v u) v, hc2 v u v, ← G.mul_assoc]
    _ = G.mul (G.mul u (G.mul (G.mul u v) v)) (comm G v u) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul (G.mul u u) (G.mul v v)) (comm G v u) := by
          rw [← G.mul_assoc u (G.mul u v) v, ← G.mul_assoc u u v, G.mul_assoc (G.mul u u) v v]

/-- Equivalent form: `u^2 * v^2 = (u * v)^2 * [u, v]`. -/
theorem sq_mul_sq (hc2 : IsClass2Nilpotent G) (u v : Fin n) :
    G.mul (G.mul u u) (G.mul v v) = G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v) := by
  rw [sq_mul_eq G hc2 u v, G.mul_assoc (G.mul (G.mul u u) (G.mul v v)),
      ← comm_inv_swap G v u, G.mul_inv, G.mul_one]

/-- Key invariance lemma for Sabatini's Baer 2-cocycle:
    if `u1^2 * z1 = u2^2 * z2` with `z1, z2 ∈ Z(G)`, then `[u1, v]^2 = [u2, v]^2` for EVERY `v`! -/
theorem comm_sq_well_defined (hc2 : IsClass2Nilpotent G) {u1 u2 z1 z2 : Fin n}
    (hz1 : IsCentral G z1) (hz2 : IsCentral G z2)
    (heq : G.mul (G.mul u1 u1) z1 = G.mul (G.mul u2 u2) z2) (v : Fin n) :
    G.mul (comm G u1 v) (comm G u1 v) = G.mul (comm G u2 v) (comm G u2 v) := by
  let w := G.mul u1 (G.inv u2)
  have hu12 : G.mul (G.mul u1 u1) (G.mul (G.inv u2) (G.inv u2)) = G.mul z2 (G.inv z1) := by
    have h1 : G.mul (G.mul u1 u1) (G.inv (G.mul u2 u2)) = G.mul z2 (G.inv z1) := by
      apply mul_right_cancel G (c := z1)
      rw [G.mul_assoc, ← hz1 (G.inv (G.mul u2 u2)), ← G.mul_assoc, heq,
          G.mul_assoc z2 (G.inv z1) z1, G.inv_mul, G.mul_one,
          G.mul_assoc, hz2 (G.inv (G.mul u2 u2)), ← G.mul_assoc, G.mul_inv, G.one_mul]
    rw [inv_mul_rev G u2 u2] at h1
    exact h1
  have hw2_central : IsCentral G (G.mul w w) := by
    have hsq := sq_mul_eq G hc2 u1 (G.inv u2)
    change G.mul w w = G.mul (G.mul (G.mul u1 u1) (G.mul (G.inv u2) (G.inv u2))) (comm G (G.inv u2) u1) at hsq
    rw [hsq, hu12]
    exact central_mul G (central_mul G hz2 (central_inv G hz1)) (hc2 (G.inv u2) u1)
  have hc_w2 : comm G (G.mul w w) v = G.one := comm_central_left G hw2_central v
  rw [comm_mul_left G hc2 w w v] at hc_w2
  have hc_w : comm G w v = G.mul (comm G u1 v) (G.inv (comm G u2 v)) := by
    dsimp only [w]
    rw [comm_mul_left G hc2 u1 (G.inv u2) v, comm_inv_left G hc2 u2 v]
  rw [hc_w] at hc_w2
  have hcomm_c : G.mul (G.mul (comm G u1 v) (G.inv (comm G u2 v)))
                       (G.mul (comm G u1 v) (G.inv (comm G u2 v))) =
                 G.mul (G.mul (comm G u1 v) (comm G u1 v))
                       (G.inv (G.mul (comm G u2 v) (comm G u2 v))) := by
    rw [inv_mul_rev G, G.mul_assoc, ← G.mul_assoc (G.inv (comm G u2 v)) (comm G u1 v),
        central_inv G (hc2 u2 v) (comm G u1 v), G.mul_assoc, ← G.mul_assoc (comm G u1 v) (comm G u1 v)]
  rw [hcomm_c] at hc_w2
  have hinv := inv_unique G hc_w2
  have h2 := congrArg G.inv hinv
  rw [inv_inv G, inv_inv G] at h2
  exact h2

end Class2Algebra

/-! ## Section 4. Sabatini Even-Order Baer Abelianization on `H_0 = G^2 Z(G)` -/

section SabatiniBaer

variable {n : Nat} (G : FinGroup n)

/-- Computable search for a root `u ∈ G` witnessing `a ∈ G^2 Z(G)` (i.e. `(u^2)⁻¹ * a ∈ Z(G)`). -/
def findRoot (a : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun u => isCentralB G (G.mul (G.inv (G.mul u u)) a)

/-- Computable Boolean membership test for Sabatini's subgroup `H_0 = G^2 Z(G)`. -/
def inH0 (a : Fin n) : Bool :=
  (findRoot G a).isSome

/-- Canonical list of elements of `H_0 = G^2 Z(G)`. -/
def h0List : List (Fin n) :=
  (List.finRange n).filter (inH0 G)

theorem findRoot_some_iff (a u : Fin n) :
    findRoot G a = some u → IsCentral G (G.mul (G.inv (G.mul u u)) a) := by
  intro h
  have hp := List.find?_some h
  exact (isCentralB_iff G _).mp hp

theorem inH0_iff (a : Fin n) :
    inH0 G a = true ↔ ∃ u z : Fin n, IsCentral G z ∧ a = G.mul (G.mul u u) z := by
  unfold inH0
  constructor
  · intro h
    cases hf : findRoot G a with
    | none => rw [hf] at h; cases h
    | some u =>
      refine ⟨u, G.mul (G.inv (G.mul u u)) a, findRoot_some_iff G a u hf, ?_⟩
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  · rintro ⟨u, z, hz, rfl⟩
    have htest : isCentralB G (G.mul (G.inv (G.mul u u)) (G.mul (G.mul u u) z)) = true := by
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      exact (isCentralB_iff G z).mpr hz
    cases hf : findRoot G (G.mul (G.mul u u) z) with
    | some _ => rfl
    | none =>
      have hall := List.find?_eq_none.mp hf u (List.mem_finRange u)
      rw [htest] at hall; exact False.elim (hall rfl)

theorem inH0_one : inH0 G G.one = true := by
  rw [inH0_iff]
  exact ⟨G.one, G.one, central_one G, by rw [G.one_mul, G.one_mul]⟩

theorem inH0_of_central {z : Fin n} (hz : IsCentral G z) : inH0 G z = true := by
  rw [inH0_iff]
  exact ⟨G.one, z, hz, by rw [G.one_mul, G.one_mul]⟩

theorem inH0_mul (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) : inH0 G (G.mul a b) = true := by
  obtain ⟨u, z, hz, rfl⟩ := (inH0_iff G a).mp ha
  obtain ⟨v, t, ht, rfl⟩ := (inH0_iff G b).mp hb
  rw [inH0_iff]
  refine ⟨G.mul u v, G.mul (comm G u v) (G.mul z t),
    central_mul G (hc2 u v) (central_mul G hz ht), ?_⟩
  calc G.mul (G.mul (G.mul u u) z) (G.mul (G.mul v v) t)
      = G.mul (G.mul (G.mul u u) (G.mul v v)) (G.mul z t) := by
          rw [G.mul_assoc, ← G.mul_assoc z (G.mul v v) t, hz (G.mul v v),
              G.mul_assoc (G.mul v v) z t, ← G.mul_assoc]
    _ = G.mul (G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v)) (G.mul z t) := by
          rw [sq_mul_sq G hc2 u v]
    _ = G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul z t)) :=
          G.mul_assoc _ _ _

theorem inH0_inv {a : Fin n} (ha : inH0 G a = true) : inH0 G (G.inv a) = true := by
  obtain ⟨u, z, hz, rfl⟩ := (inH0_iff G a).mp ha
  rw [inH0_iff]
  refine ⟨G.inv u, G.inv z, central_inv G hz, ?_⟩
  rw [inv_mul_rev G, inv_mul_rev G, central_inv G hz]

/-- Canonical root extractor `rootOf G a`: equals `u` when `findRoot G a = some u`, else `G.one`. -/
def rootOf (a : Fin n) : Fin n :=
  match findRoot G a with
  | some u => u
  | none => G.one

theorem rootOf_spec {a : Fin n} (ha : inH0 G a = true) :
    ∃ z : Fin n, IsCentral G z ∧ a = G.mul (G.mul (rootOf G a) (rootOf G a)) z := by
  unfold inH0 at ha
  unfold rootOf
  cases hf : findRoot G a with
  | none => rw [hf] at ha; cases ha
  | some u =>
    exact ⟨G.mul (G.inv (G.mul u u)) a, findRoot_some_iff G a u hf,
      by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩

/-- Sabatini's alternating bimultiplicative central 2-cocycle `β(a, b) = [rootOf a, rootOf b]^2`. -/
def baerBeta (a b : Fin n) : Fin n :=
  let c := comm G (rootOf G a) (rootOf G b)
  G.mul c c

theorem baerBeta_central (hc2 : IsClass2Nilpotent G) (a b : Fin n) :
    IsCentral G (baerBeta G a b) :=
  central_mul G (hc2 _ _) (hc2 _ _)

/-- Exact evaluation formula: for ANY representations `a = u^2 * z` and `b = v^2 * t`
    with `z, t ∈ Z(G)`, `baerBeta G a b = [u, v]^2`! -/
theorem baerBeta_eq_of_rep (hc2 : IsClass2Nilpotent G) {a b u v z t : Fin n}
    (hz : IsCentral G z) (ht : IsCentral G t)
    (ha : a = G.mul (G.mul u u) z) (hb : b = G.mul (G.mul v v) t) :
    baerBeta G a b = G.mul (comm G u v) (comm G u v) := by
  have ha0 : inH0 G a = true := (inH0_iff G a).mpr ⟨u, z, hz, ha⟩
  have hb0 : inH0 G b = true := (inH0_iff G b).mpr ⟨v, t, ht, hb⟩
  obtain ⟨za, hza, ha_root⟩ := rootOf_spec G ha0
  obtain ⟨zb, hzb, hb_root⟩ := rootOf_spec G hb0
  have h1 : G.mul (comm G (rootOf G a) (rootOf G b)) (comm G (rootOf G a) (rootOf G b)) =
            G.mul (comm G u (rootOf G b)) (comm G u (rootOf G b)) :=
    comm_sq_well_defined G hc2 hza hz (ha_root.symm.trans ha) (rootOf G b)
  have h2_swap : G.mul (comm G (rootOf G b) u) (comm G (rootOf G b) u) =
                 G.mul (comm G v u) (comm G v u) :=
    comm_sq_well_defined G hc2 hzb ht (hb_root.symm.trans hb) u
  have h2 : G.mul (comm G u (rootOf G b)) (comm G u (rootOf G b)) =
            G.mul (comm G u v) (comm G u v) := by
    have hi := congrArg G.inv h2_swap
    rw [inv_mul_rev G, inv_mul_rev G, comm_inv_swap G, comm_inv_swap G] at hi
    exact hi
  unfold baerBeta
  exact h1.trans h2

theorem baerBeta_self (a : Fin n) : baerBeta G a a = G.one := by
  unfold baerBeta; rw [comm_self G, G.one_mul]

theorem baerBeta_inv_swap (a b : Fin n) :
    G.inv (baerBeta G a b) = baerBeta G b a := by
  unfold baerBeta
  rw [inv_mul_rev G, comm_inv_swap G]

theorem baerBeta_central_left (hc2 : IsClass2Nilpotent G) {z : Fin n}
    (hz : IsCentral G z) {b : Fin n} (hb : inH0 G b = true) :
    baerBeta G z b = G.one := by
  obtain ⟨v, t, ht, rfl⟩ := (inH0_iff G b).mp hb
  rw [baerBeta_eq_of_rep G hc2 hz ht (by rw [G.one_mul, G.one_mul]) rfl,
      comm_central_left G (central_one G), G.one_mul]

theorem baerBeta_central_right (hc2 : IsClass2Nilpotent G) {a : Fin n}
    (ha : inH0 G a = true) {z : Fin n} (hz : IsCentral G z) :
    baerBeta G a z = G.one := by
  obtain ⟨u, r, hr, rfl⟩ := (inH0_iff G a).mp ha
  rw [baerBeta_eq_of_rep G hc2 hr hz rfl (by rw [G.one_mul, G.one_mul]),
      comm_central_right G (central_one G), G.one_mul]

theorem baerBeta_mul_left (hc2 : IsClass2Nilpotent G) {a b c : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) (hc : inH0 G c = true) :
    baerBeta G (G.mul a b) c = G.mul (baerBeta G a c) (baerBeta G b c) := by
  obtain ⟨u, za, hza, rfl⟩ := (inH0_iff G a).mp ha
  obtain ⟨v, zb, hzb, rfl⟩ := (inH0_iff G b).mp hb
  obtain ⟨w, zc, hzc, rfl⟩ := (inH0_iff G c).mp hc
  have hab : G.mul (G.mul (G.mul u u) za) (G.mul (G.mul v v) zb) =
             G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul za zb)) := by
    calc G.mul (G.mul (G.mul u u) za) (G.mul (G.mul v v) zb)
        = G.mul (G.mul (G.mul u u) (G.mul v v)) (G.mul za zb) := by
            rw [G.mul_assoc, ← G.mul_assoc za (G.mul v v) zb, hza (G.mul v v),
                G.mul_assoc (G.mul v v) za zb, ← G.mul_assoc]
      _ = G.mul (G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v)) (G.mul za zb) := by
            rw [sq_mul_sq G hc2 u v]
      _ = G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul za zb)) :=
            G.mul_assoc _ _ _
  rw [baerBeta_eq_of_rep G hc2 (central_mul G (hc2 u v) (central_mul G hza hzb)) hzc hab rfl,
      baerBeta_eq_of_rep G hc2 hza hzc rfl rfl,
      baerBeta_eq_of_rep G hc2 hzb hzc rfl rfl,
      comm_mul_left G hc2 u v w]
  rw [G.mul_assoc, ← G.mul_assoc (comm G v w) (comm G u w),
      hc2 v w (comm G u w), G.mul_assoc, ← G.mul_assoc (comm G u w) (comm G u w)]

theorem baerBeta_mul_right (hc2 : IsClass2Nilpotent G) {a b c : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) (hc : inH0 G c = true) :
    baerBeta G a (G.mul b c) = G.mul (baerBeta G a b) (baerBeta G a c) := by
  have h1 := congrArg G.inv (baerBeta_mul_left G hc2 hb hc ha)
  rw [baerBeta_inv_swap G, inv_mul_rev G, baerBeta_inv_swap G, baerBeta_inv_swap G,
      baerBeta_central G hc2 a c (baerBeta G a b)] at h1
  exact h1

/-- Commutator identity on `H_0`: `[a, b] = β(a, b)^2`! -/
theorem comm_eq_baerBeta_sq (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) :
    comm G a b = G.mul (baerBeta G a b) (baerBeta G a b) := by
  obtain ⟨u, za, hza, rfl⟩ := (inH0_iff G a).mp ha
  obtain ⟨v, zb, hzb, rfl⟩ := (inH0_iff G b).mp hb
  rw [baerBeta_eq_of_rep G hc2 hza hzb rfl rfl]
  rw [comm_mul_left G hc2 (G.mul u u) za, comm_central_left G hza, G.mul_one,
      comm_mul_right G hc2 (G.mul u u) (G.mul v v) zb, comm_central_right G hzb, G.mul_one,
      comm_mul_left G hc2 u u (G.mul v v), comm_mul_right G hc2 u v v]

/-- Sabatini's Baer-abelianized product on `H_0`: `a ⊕ b := a * b * β(a, b)⁻¹`. -/
def baerMul (a b : Fin n) : Fin n :=
  G.mul (G.mul a b) (G.inv (baerBeta G a b))

theorem inH0_baerMul (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) : inH0 G (baerMul G a b) = true :=
  inH0_mul G hc2 (inH0_mul G hc2 ha hb) (inH0_of_central G (central_inv G (baerBeta_central G hc2 a b)))

theorem baerMul_comm (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) :
    baerMul G a b = baerMul G b a := by
  unfold baerMul
  rw [mul_eq_swap_comm G hc2 a b, comm_eq_baerBeta_sq G hc2 ha hb,
      G.mul_assoc (G.mul b a), G.mul_assoc (baerBeta G a b), G.mul_inv, G.mul_one,
      ← baerBeta_inv_swap G b a]

theorem baerMul_assoc (hc2 : IsClass2Nilpotent G) {a b c : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) (hc : inH0 G c = true) :
    baerMul G (baerMul G a b) c = baerMul G a (baerMul G b c) := by
  have hab : inH0 G (G.mul a b) = true := inH0_mul G hc2 ha hb
  have hbc : inH0 G (G.mul b c) = true := inH0_mul G hc2 hb hc
  have hbab : IsCentral G (G.inv (baerBeta G a b)) := central_inv G (baerBeta_central G hc2 a b)
  have hbbc : IsCentral G (G.inv (baerBeta G b c)) := central_inv G (baerBeta_central G hc2 b c)
  have hbl : baerBeta G (baerMul G a b) c = G.mul (baerBeta G a c) (baerBeta G b c) := by
    unfold baerMul
    rw [baerBeta_mul_left G hc2 hab (inH0_of_central G hbab) hc,
        baerBeta_central_left G hc2 hbab hc, G.mul_one,
        baerBeta_mul_left G hc2 ha hb hc]
  have hbr : baerBeta G a (baerMul G b c) = G.mul (baerBeta G a b) (baerBeta G a c) := by
    unfold baerMul
    rw [baerBeta_mul_right G hc2 ha hbc (inH0_of_central G hbbc),
        baerBeta_central_right G hc2 ha hbbc, G.mul_one,
        baerBeta_mul_right G hc2 ha hb hc]
  change G.mul (G.mul (baerMul G a b) c) (G.inv (baerBeta G (baerMul G a b) c)) =
         G.mul (G.mul a (baerMul G b c)) (G.inv (baerBeta G a (baerMul G b c)))
  rw [hbl, hbr, inv_mul_rev G, inv_mul_rev G]
  unfold baerMul
  have hL : G.mul (G.mul (G.mul (G.mul a b) (G.inv (baerBeta G a b))) c)
                  (G.mul (G.inv (baerBeta G b c)) (G.inv (baerBeta G a c))) =
            G.mul (G.mul (G.mul a b) c)
                  (G.mul (G.inv (baerBeta G a b)) (G.mul (G.inv (baerBeta G b c)) (G.inv (baerBeta G a c)))) := by
    rw [G.mul_assoc (G.mul a b) (G.inv (baerBeta G a b)) c, hbab c,
        ← G.mul_assoc (G.mul a b) c (G.inv (baerBeta G a b)), G.mul_assoc]
  have hR : G.mul (G.mul a (G.mul (G.mul b c) (G.inv (baerBeta G b c))))
                  (G.mul (G.inv (baerBeta G a c)) (G.inv (baerBeta G a b))) =
            G.mul (G.mul (G.mul a b) c)
                  (G.mul (G.inv (baerBeta G b c)) (G.mul (G.inv (baerBeta G a c)) (G.inv (baerBeta G a b)))) := by
    rw [← G.mul_assoc a (G.mul b c) (G.inv (baerBeta G b c)), ← G.mul_assoc a b c, G.mul_assoc]
  rw [hL, hR]
  congr 1
  rw [hbab _, G.mul_assoc]

theorem baerMul_one_left (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G G.one a = a := by
  unfold baerMul
  rw [G.one_mul, baerBeta_central_left G hc2 (central_one G) ha, inv_one G, G.mul_one]

theorem baerMul_one_right (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G a G.one = a := by
  rw [baerMul_comm G hc2 ha (inH0_one G), baerMul_one_left G hc2 ha]

theorem baerMul_inv_left (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G (G.inv a) a = G.one := by
  have hinv_b : baerBeta G (G.inv a) a = G.one := by
    have h1 := baerBeta_mul_left G hc2 (inH0_inv G ha) ha ha
    rw [G.inv_mul, baerBeta_central_left G hc2 (central_one G) ha, baerBeta_self G a, G.mul_one] at h1
    exact h1.symm
  unfold baerMul
  rw [G.inv_mul, hinv_b, inv_one G, G.mul_one]

theorem baerMul_inv_right (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G a (G.inv a) = G.one := by
  rw [baerMul_comm G hc2 ha (inH0_inv G ha), baerMul_inv_left G hc2 ha]

/-! ### Explicit `FinGroup (h0List G).length` packaging for `(H_0, ·)` and `(H_0, ⊕)` -/

private theorem h0List_nodup : (h0List G).Nodup :=
  List.Pairwise.filter (inH0 G) (List.nodup_finRange n)

private theorem mem_h0List_iff (a : Fin n) : a ∈ h0List G ↔ inH0 G a = true := by
  simp [h0List]

/-- Lookup index of `a ∈ H_0` in `h0List G`. -/
def h0Idx (a : Fin n) (ha : inH0 G a = true) : Fin (h0List G).length :=
  let rec go : (l : List (Fin n)) → a ∈ l → Fin l.length
    | [], hm => False.elim (by cases hm)
    | x :: xs, hm =>
      if h : a = x then ⟨0, Nat.zero_lt_succ _⟩
      else
        let r := go xs (by
          cases List.mem_cons.mp hm with
          | inl he => exact False.elim (h he)
          | inr hr => exact hr)
        ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
  go (h0List G) ((mem_h0List_iff G a).mpr ha)

private theorem h0List_get_h0Idx (a : Fin n) (ha : inH0 G a = true) :
    (h0List G).get (h0Idx G a ha) = a := by
  unfold h0Idx
  have hgen : ∀ (l : List (Fin n)) (hm : a ∈ l), l.get (h0Idx.go a l hm) = a := by
    intro l; induction l with
    | nil => intro hm; cases hm
    | cons x xs ih =>
      intro hm; unfold h0Idx.go
      split
      · rename_i h; exact h.symm
      · exact ih _
  exact hgen (h0List G) ((mem_h0List_iff G a).mpr ha)

private theorem h0List_get_inj : ∀ i j : Fin (h0List G).length,
    (h0List G).get i = (h0List G).get j → i = j := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j := by
    intro l; induction l with
    | nil => intro _ i; exact Fin.elim0 i
    | cons x xs ih =>
      intro hnd i j heq
      have ⟨hx, hnd_xs⟩ := List.nodup_cons.mp hnd
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨b + 1, hb⟩ =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hm : xs[b]'(Nat.lt_of_succ_lt_succ hb) ∈ xs := List.getElem_mem _
        rw [← heq] at hm; exact False.elim (hx hm)
      | ⟨a + 1, ha⟩, ⟨0, _⟩ =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hm : xs[a]'(Nat.lt_of_succ_lt_succ ha) ∈ xs := List.getElem_mem _
        rw [heq] at hm; exact False.elim (hx hm)
      | ⟨a + 1, ha⟩, ⟨b + 1, hb⟩ =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ] at heq
        have h := ih hnd_xs ⟨a, Nat.lt_of_succ_lt_succ ha⟩ ⟨b, Nat.lt_of_succ_lt_succ hb⟩ heq
        exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega)
  exact hgen (h0List G) (h0List_nodup G)

private theorem h0List_get_inH0 (i : Fin (h0List G).length) :
    inH0 G ((h0List G).get i) = true :=
  (mem_h0List_iff G _).mp (List.get_mem (h0List G) i)

/-- The original (possibly non-abelian) subgroup `(H_0, ·)` as a `FinGroup`. -/
def sabatiniSubgroup (hc2 : IsClass2Nilpotent G) : FinGroup (h0List G).length where
  mul i j := h0Idx G (G.mul ((h0List G).get i) ((h0List G).get j))
    (inH0_mul G hc2 (h0List_get_inH0 G i) (h0List_get_inH0 G j))
  one := h0Idx G G.one (inH0_one G)
  inv i := h0Idx G (G.inv ((h0List G).get i)) (inH0_inv G (h0List_get_inH0 G i))
  mul_assoc a b c := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.mul_assoc])
  one_mul a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.one_mul])
  mul_one a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.mul_one])
  inv_mul a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.inv_mul])
  mul_inv a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.mul_inv])

/-- Canonical subgroup embedding `H_0 ↪ G`. -/
def sabatiniSubgroupEmb (hc2 : IsClass2Nilpotent G) :
    SubgroupEmb (sabatiniSubgroup G hc2) G where
  embed i := (h0List G).get i
  embed_inj := h0List_get_inj G
  embed_mul i j := h0List_get_h0Idx G _ (inH0_mul G hc2 (h0List_get_inH0 G i) (h0List_get_inH0 G j))

/-- Sabatini's **ABELIAN** Baer group `(H_0, ⊕)` on the EXACT same carrier `Fin (h0List G).length`! -/
def sabatiniBaerAbelian (hc2 : IsClass2Nilpotent G) : FinGroup (h0List G).length where
  mul i j := h0Idx G (baerMul G ((h0List G).get i) ((h0List G).get j))
    (inH0_baerMul G hc2 (h0List_get_inH0 G i) (h0List_get_inH0 G j))
  one := h0Idx G G.one (inH0_one G)
  inv i := h0Idx G (G.inv ((h0List G).get i)) (inH0_inv G (h0List_get_inH0 G i))
  mul_assoc a b c := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_assoc G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b) (h0List_get_inH0 G c))
  one_mul a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_one_left G hc2 (h0List_get_inH0 G a))
  mul_one a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_one_right G hc2 (h0List_get_inH0 G a))
  inv_mul a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_inv_left G hc2 (h0List_get_inH0 G a))
  mul_inv a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_inv_right G hc2 (h0List_get_inH0 G a))

private theorem sabatiniSubgroup_mul_get (hc2 : IsClass2Nilpotent G) (a b : Fin (h0List G).length) :
    (h0List G).get ((sabatiniSubgroup G hc2).mul a b) = G.mul ((h0List G).get a) ((h0List G).get b) :=
  h0List_get_h0Idx G _ (inH0_mul G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b))

private theorem sabatiniBaerAbelian_mul_get (hc2 : IsClass2Nilpotent G) (a b : Fin (h0List G).length) :
    (h0List G).get ((sabatiniBaerAbelian G hc2).mul a b) = baerMul G ((h0List G).get a) ((h0List G).get b) :=
  h0List_get_h0Idx G _ (inH0_baerMul G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b))

/-- `sabatiniBaerAbelian G hc2` is strictly ABELIAN! -/
theorem sabatiniBaerAbelian_isAbelian (hc2 : IsClass2Nilpotent G) :
    IsAbelian (sabatiniBaerAbelian G hc2) := by
  intro a b
  apply h0List_get_inj G
  rw [sabatiniBaerAbelian_mul_get, sabatiniBaerAbelian_mul_get]
  exact baerMul_comm G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b)

private theorem powG_inH0 (hc2 : IsClass2Nilpotent G) {d : Fin n} (hd : inH0 G d = true) :
    ∀ j : Nat, inH0 G (powG G d j) = true
  | 0 => inH0_one G
  | j + 1 => inH0_mul G hc2 (powG_inH0 hc2 hd j) hd

private theorem baerBeta_pow_right (hc2 : IsClass2Nilpotent G) {a d : Fin n}
    (ha : inH0 G a = true) (hd : inH0 G d = true) :
    ∀ j : Nat, baerBeta G a (powG G d j) = powG G (baerBeta G a d) j
  | 0 => baerBeta_central_right G hc2 ha (central_one G)
  | j + 1 => by
      simp only [powG]
      rw [baerBeta_mul_right G hc2 ha (powG_inH0 G hc2 hd j) hd, baerBeta_pow_right hc2 ha hd j]

private theorem baerBeta_pow_self (hc2 : IsClass2Nilpotent G) {d : Fin n} (hd : inH0 G d = true) :
    ∀ j : Nat, baerBeta G (powG G d j) d = G.one
  | 0 => baerBeta_central_left G hc2 (central_one G) hd
  | j + 1 => by
      simp only [powG]
      rw [baerBeta_mul_left G hc2 (powG_inH0 G hc2 hd j) hd hd,
          baerBeta_pow_self hc2 hd j, baerBeta_self G d, G.one_mul]

private theorem powG_sabatini_eq_baer (hc2 : IsClass2Nilpotent G) (d : Fin (h0List G).length) :
    ∀ j : Nat,
      (h0List G).get (powG (sabatiniBaerAbelian G hc2) d j) = powG G ((h0List G).get d) j
  | 0 => h0List_get_h0Idx G G.one (inH0_one G)
  | j + 1 => by
      simp only [powG]
      rw [sabatiniBaerAbelian_mul_get, powG_sabatini_eq_baer hc2 d j]
      unfold baerMul
      rw [baerBeta_pow_self G hc2 (h0List_get_inH0 G d) j, inv_one G, G.mul_one]

private theorem powG_sabatiniSubgroup_get (hc2 : IsClass2Nilpotent G) (d : Fin (h0List G).length) :
    ∀ j : Nat,
      (h0List G).get (powG (sabatiniSubgroup G hc2) d j) = powG G ((h0List G).get d) j
  | 0 => h0List_get_h0Idx G G.one (inH0_one G)
  | j + 1 => by
      simp only [powG]
      rw [sabatiniSubgroup_mul_get, powG_sabatiniSubgroup_get hc2 d j]

private theorem inv_powG_central {z : Fin n} (hz : IsCentral G z) :
    ∀ j : Nat, G.inv (powG G z j) = powG G (G.inv z) j
  | 0 => inv_one G
  | j + 1 => by
      simp only [powG, inv_mul_rev G, inv_powG_central hz j]
      exact central_inv G hz (powG G (G.inv z) j)

/-- **HEADLINE THEOREM 4A (Sabatini 2026 Even-Order Baer Abelianization `k`-AP Equivalence)**:
    For EVERY finite class-2 nilpotent group `G` (EVEN OR ODD order!), EVERY `k : Nat`,
    and EVERY subset `S : Fin |H_0| → Bool` of `H_0 = G^2 Z(G)`:
      `HasKAP (sabatiniSubgroup G hc2) k S ↔ HasKAP (sabatiniBaerAbelian G hc2) k S`! -/
theorem sabatini_baer_hasKAP_iff (hc2 : IsClass2Nilpotent G) (k : Nat)
    (S : Fin (h0List G).length → Bool) :
    HasKAP (sabatiniSubgroup G hc2) k S ↔ HasKAP (sabatiniBaerAbelian G hc2) k S := by
  let Hmul := sabatiniSubgroup G hc2
  let Hbaer := sabatiniBaerAbelian G hc2
  have hterm_eq : ∀ (a d : Fin (h0List G).length),
      let aG := (h0List G).get a
      let dG := (h0List G).get d
      let d' : Fin (h0List G).length :=
        h0Idx G (G.mul dG (G.inv (baerBeta G aG dG)))
          (inH0_mul G hc2 (h0List_get_inH0 G d)
            (inH0_of_central G (central_inv G (baerBeta_central G hc2 aG dG))))
      ∀ j : Nat, Hbaer.mul a (powG Hbaer d j) = Hmul.mul a (powG Hmul d' j) := by
    intro a d aG dG d' j
    apply h0List_get_inj G
    rw [sabatiniBaerAbelian_mul_get, sabatiniSubgroup_mul_get,
        powG_sabatini_eq_baer G hc2 d j, powG_sabatiniSubgroup_get G hc2 d' j]
    have hd'_get : (h0List G).get d' = G.mul dG (G.inv (baerBeta G aG dG)) := h0List_get_h0Idx G _ _
    rw [hd'_get]
    unfold baerMul
    have hbc := baerBeta_central G hc2 aG dG
    rw [baerBeta_pow_right G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G d) j,
        inv_powG_central G hbc j,
        powG_comm_mul G dG (G.inv (baerBeta G aG dG)) (central_inv G hbc dG) j,
        G.mul_assoc]
  constructor
  · rintro ⟨a, d', hdist, hmem⟩
    let aG := (h0List G).get a
    let d'G := (h0List G).get d'
    let d : Fin (h0List G).length :=
      h0Idx G (G.mul d'G (baerBeta G aG d'G))
        (inH0_mul G hc2 (h0List_get_inH0 G d')
          (inH0_of_central G (baerBeta_central G hc2 aG d'G)))
    have hd_get : (h0List G).get d = G.mul d'G (baerBeta G aG d'G) := h0List_get_h0Idx G _ _
    have hbeta_eq : baerBeta G aG ((h0List G).get d) = baerBeta G aG d'G := by
      rw [hd_get,
          baerBeta_mul_right G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G d')
            (inH0_of_central G (baerBeta_central G hc2 aG d'G)),
          baerBeta_central_right G hc2 (h0List_get_inH0 G a) (baerBeta_central G hc2 aG d'G),
          G.mul_one]
    have hd'_recover :
        h0Idx G (G.mul ((h0List G).get d) (G.inv (baerBeta G aG ((h0List G).get d))))
          (inH0_mul G hc2 (h0List_get_inH0 G d)
            (inH0_of_central G (central_inv G (baerBeta_central G hc2 aG ((h0List G).get d))))) = d' := by
      apply h0List_get_inj G
      rw [h0List_get_h0Idx, hbeta_eq, hd_get, G.mul_assoc, G.mul_inv, G.mul_one]
    have hmatch : ∀ j : Nat, Hbaer.mul a (powG Hbaer d j) = Hmul.mul a (powG Hmul d' j) := by
      intro j
      have h := hterm_eq a d j
      rw [hd'_recover] at h
      exact h
    refine ⟨a, d, ?_, ?_⟩
    · intro i j hij hjk; rw [hmatch i, hmatch j]; exact hdist i j hij hjk
    · intro j hj; rw [hmatch j]; exact hmem j hj
  · rintro ⟨a, d, hdist, hmem⟩
    let aG := (h0List G).get a
    let dG := (h0List G).get d
    let d' : Fin (h0List G).length :=
      h0Idx G (G.mul dG (G.inv (baerBeta G aG dG)))
        (inH0_mul G hc2 (h0List_get_inH0 G d)
          (inH0_of_central G (central_inv G (baerBeta_central G hc2 aG dG))))
    refine ⟨a, d', ?_, ?_⟩
    · intro i j hij hjk
      rw [← hterm_eq a d i, ← hterm_eq a d j]
      exact hdist i j hij hjk
    · intro j hj
      rw [← hterm_eq a d j]
      exact hmem j hj

/-- **HEADLINE THEOREM 4B (Combined Sabatini 2026 Class-2 Abelian Density Transfer)**:
    For ANY finite class-2 nilpotent group `G` (`FinGroup n`, even OR odd order!) and ANY `k`,
    if the **ABELIAN** Baer group `sabatiniBaerAbelian G hc2` of order `m = |G^2 Z(G)|` satisfies
    `r_k(H_0^{ab}) ≤ M`, then EVERY `k`-AP-free subset `S ⊆ G` satisfies:
      `|G^2 Z(G)| * |S| ≤ |G| * M`! -/
theorem sabatini_class2_abelian_density_transfer (hc2 : IsClass2Nilpotent G) (k M : Nat)
    (hAb : KAPUpperBound (sabatiniBaerAbelian G hc2) k M) :
    ∀ S : Fin n → Bool, KAPFree G k S → (h0List G).length * subsetCard S ≤ n * M := by
  have hSub : KAPUpperBound (sabatiniSubgroup G hc2) k M := by
    intro S hfree
    apply hAb S
    intro hbaer
    exact hfree ((sabatini_baer_hasKAP_iff G hc2 k S).mpr hbaer)
  exact subgroup_upper_bound_transfer (sabatiniSubgroup G hc2) G (sabatiniSubgroupEmb G hc2) k M hSub

/-- **COROLLARY 4C (Odd-Order / Square-Surjective Zero-Loss Baer Abelianization)**:
    When EVERY element of a class-2 nilpotent group `G` has a square root,
    the ABELIAN group `baerAbelianFull G hc2 hsq` on `Fin n` has **IDENTICAL**
    `k`-AP-free subsets to `(G, ·)` for EVERY `k : Nat`! -/
def baerAbelianFull (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) : FinGroup n where
  mul := baerMul G
  one := G.one
  inv := G.inv
  mul_assoc a b c := by
    have hin : ∀ x : Fin n, inH0 G x = true := fun x => by
      obtain ⟨u, hu⟩ := hsq x
      exact (inH0_iff G x).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩
    exact baerMul_assoc G hc2 (hin a) (hin b) (hin c)
  one_mul a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_one_left G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)
  mul_one a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_one_right G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)
  inv_mul a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_inv_left G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)
  mul_inv a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_inv_right G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)

theorem baerAbelianFull_isAbelian (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) :
    IsAbelian (baerAbelianFull G hc2 hsq) := by
  intro a b
  have hin : ∀ x : Fin n, inH0 G x = true := fun x => by
    obtain ⟨u, hu⟩ := hsq x
    exact (inH0_iff G x).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩
  exact baerMul_comm G hc2 (hin a) (hin b)

theorem odd_class2_full_baer_hasKAP_iff (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) (k : Nat) (S : Fin n → Bool) :
    HasKAP G k S ↔ HasKAP (baerAbelianFull G hc2 hsq) k S := by
  have hin : ∀ x : Fin n, inH0 G x = true := fun x => by
    obtain ⟨u, hu⟩ := hsq x
    exact (inH0_iff G x).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩
  let Gab := baerAbelianFull G hc2 hsq
  have hpow_eq : ∀ (d : Fin n) (j : Nat), powG Gab d j = powG G d j := by
    intro d j; induction j with
    | zero => rfl
    | succ m ih =>
      simp only [powG, ih]
      change baerMul G (powG G d m) d = G.mul (powG G d m) d
      unfold baerMul
      rw [baerBeta_pow_self G hc2 (hin d) m, inv_one G, G.mul_one]
  have hterm : ∀ (a d : Fin n) (j : Nat),
      Gab.mul a (powG Gab d j) = G.mul a (powG G (G.mul d (G.inv (baerBeta G a d))) j) := by
    intro a d j
    rw [hpow_eq d j]
    change baerMul G a (powG G d j) = _
    unfold baerMul
    have hbc := baerBeta_central G hc2 a d
    rw [baerBeta_pow_right G hc2 (hin a) (hin d) j,
        inv_powG_central G hbc j,
        powG_comm_mul G d (G.inv (baerBeta G a d)) (central_inv G hbc d) j,
        G.mul_assoc]
  constructor
  · rintro ⟨a, d', hdist, hmem⟩
    let d := G.mul d' (baerBeta G a d')
    have hbeta : baerBeta G a d = baerBeta G a d' := by
      dsimp only [d]
      rw [baerBeta_mul_right G hc2 (hin a) (hin d') (hin _),
          baerBeta_central_right G hc2 (hin a) (baerBeta_central G hc2 a d'), G.mul_one]
    have hd_rec : G.mul d (G.inv (baerBeta G a d)) = d' := by
      dsimp only [d]; rw [hbeta, G.mul_assoc, G.mul_inv, G.mul_one]
    refine ⟨a, d, ?_, ?_⟩
    · intro i j hij hjk; rw [hterm a d i, hterm a d j, hd_rec]; exact hdist i j hij hjk
    · intro j hj; rw [hterm a d j, hd_rec]; exact hmem j hj
  · rintro ⟨a, d, hdist, hmem⟩
    refine ⟨a, G.mul d (G.inv (baerBeta G a d)), ?_, ?_⟩
    · intro i j hij hjk; rw [← hterm a d i, ← hterm a d j]; exact hdist i j hij hjk
    · intro j hj; rw [← hterm a d j]; exact hmem j hj

theorem odd_class2_full_baer_exactMax_iff (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) (k M : Nat) :
    KAPExactMax G k M ↔ KAPExactMax (baerAbelianFull G hc2 hsq) k M := by
  have hfree_iff : ∀ S, KAPFree G k S ↔ KAPFree (baerAbelianFull G hc2 hsq) k S :=
    fun S => not_congr (odd_class2_full_baer_hasKAP_iff G hc2 hsq k S)
  constructor <;> rintro ⟨⟨S, hSf, hSc⟩, hU⟩
  · exact ⟨⟨S, (hfree_iff S).mp hSf, hSc⟩, fun T hTf => hU T ((hfree_iff T).mpr hTf)⟩
  · exact ⟨⟨S, (hfree_iff S).mpr hSf, hSc⟩, fun T hTf => hU T ((hfree_iff T).mp hTf)⟩

end SabatiniBaer

/-! ## Section 5. Concrete Algebraic & Kernel-Checked Instantiations (`H_3`, `H_4`, `S_3` Tamper) -/

private def h3Pack (x y z : Nat) : Fin 27 :=
  ⟨9 * (x % 3) + 3 * (y % 3) + z % 3, by omega⟩

private def h3X (a : Fin 27) : Nat := a.val / 9
private def h3Y (a : Fin 27) : Nat := (a.val / 3) % 3
private def h3Z (a : Fin 27) : Nat := a.val % 3

private theorem h3Pack_x (x y z : Nat) : h3X (h3Pack x y z) = x % 3 := by
  unfold h3X h3Pack; dsimp only; omega

private theorem h3Pack_y (x y z : Nat) : h3Y (h3Pack x y z) = y % 3 := by
  unfold h3Y h3Pack; dsimp only; omega

private theorem h3Pack_z (x y z : Nat) : h3Z (h3Pack x y z) = z % 3 := by
  unfold h3Z h3Pack; dsimp only; omega

private theorem h3Pack_eta (a : Fin 27) : h3Pack (h3X a) (h3Y a) (h3Z a) = a := by
  apply Fin.ext; unfold h3Pack h3X h3Y h3Z; have ha := a.isLt; dsimp only; omega

private theorem h3Pack_eq {x1 y1 z1 x2 y2 z2 : Nat}
    (hx : x1 % 3 = x2 % 3) (hy : y1 % 3 = y2 % 3) (hz : z1 % 3 = z2 % 3) :
    h3Pack x1 y1 z1 = h3Pack x2 y2 z2 := by
  apply Fin.ext; unfold h3Pack; dsimp only; rw [hx, hy, hz]

/-- Heisenberg group `H_3` over `F_3` (order `27`, non-abelian class-2 nilpotent odd-order group):
    `(x1, y1, z1) * (x2, y2, z2) = (x1+x2, y1+y2, z1+z2+x1*y2) mod 3`. -/
def H3 : FinGroup 27 where
  mul a b := h3Pack (h3X a + h3X b) (h3Y a + h3Y b) (h3Z a + h3Z b + h3X a * h3Y b)
  one := h3Pack 0 0 0
  inv a := h3Pack (3 - h3X a) (3 - h3Y a) (3 - (h3Z a + (3 - h3X a) * h3Y a) % 3)
  mul_assoc a b c := by
    simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq
    · omega
    · omega
    · generalize h3X a = ax, h3Y a = ay, h3Z a = az,
                 h3X b = bx, h3Y b = by_, h3Z b = bz,
                 h3X c = cx, h3Y c = cy, h3Z c = cz
      have h1 : ((az + bz + ax * by_) % 3 + cz) % 3 = (az + bz + ax * by_ + cz) % 3 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (ax + bx) % 3 * cy % 3 = (ax * cy + bx * cy) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
      have h3 : (az + (bz + cz + bx * cy) % 3) % 3 = (az + bz + cz + bx * cy) % 3 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have h4 : ax * ((by_ + cy) % 3) % 3 = (ax * by_ + ax * cy) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
      rw [Nat.add_mod (az + (bz + cz + bx * cy) % 3), h3, h4, ← Nat.add_mod]
      congr 1; omega
  one_mul a := by
    rw [← h3Pack_eta a]; simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq <;> omega
  mul_one a := by
    rw [← h3Pack_eta a]; simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq <;> omega
  inv_mul a := by
    have hx : h3X a < 3 := by unfold h3X; have := a.isLt; omega
    have hy : h3Y a < 3 := by unfold h3Y; omega
    have hz : h3Z a < 3 := by unfold h3Z; omega
    simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq
    · omega
    · omega
    · have hmod : (3 - h3X a) % 3 * h3Y a % 3 = (3 - h3X a) * h3Y a % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hsub : ((3 - (h3Z a + (3 - h3X a) * h3Y a) % 3) % 3 + h3Z a + (3 - h3X a) % 3 * h3Y a) % 3 = 0 := by
        rw [Nat.add_mod ((3 - _) % 3 + _), hmod, Nat.add_mod ((3 - _) % 3), Nat.mod_mod, ← Nat.add_mod]
        omega
      exact hsub
  mul_inv a := by
    have hx : h3X a < 3 := by unfold h3X; have := a.isLt; omega
    have hy : h3Y a < 3 := by unfold h3Y; omega
    have hz : h3Z a < 3 := by unfold h3Z; omega
    simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq
    · omega
    · omega
    · have hprod : h3X a * ((3 - h3Y a) % 3) % 3 = ((3 - h3X a) * h3Y a) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : h3X a = 0 ∨ h3X a = 1 ∨ h3X a = 2 := by omega
        have h2 : h3Y a = 0 ∨ h3Y a = 1 ∨ h3Y a = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
      change _ % 3 = 0
      rw [Nat.add_mod (h3Z a + _), hprod, Nat.add_mod (h3Z a), Nat.mod_mod, ← Nat.add_mod]
      omega

theorem H3_nonAbelian : ¬ IsAbelian H3 := by
  intro h
  have := h ⟨9, by decide⟩ ⟨3, by decide⟩
  cases this

private theorem h3_mul_x (a b : Fin 27) : h3X (H3.mul a b) = (h3X a + h3X b) % 3 := h3Pack_x _ _ _
private theorem h3_mul_y (a b : Fin 27) : h3Y (H3.mul a b) = (h3Y a + h3Y b) % 3 := h3Pack_y _ _ _
private theorem h3_mul_z (a b : Fin 27) : h3Z (H3.mul a b) = (h3Z a + h3Z b + h3X a * h3Y b) % 3 := h3Pack_z _ _ _
private theorem h3_inv_x (a : Fin 27) : h3X (H3.inv a) = (3 - h3X a) % 3 := h3Pack_x _ _ _
private theorem h3_inv_y (a : Fin 27) : h3Y (H3.inv a) = (3 - h3Y a) % 3 := h3Pack_y _ _ _

theorem H3_isClass2Nilpotent : IsClass2Nilpotent H3 := by
  intro x y w
  have hcX : h3X (comm H3 x y) = 0 := by
    have hx : h3X x < 3 := by unfold h3X; have := x.isLt; omega
    have hy : h3X y < 3 := by unfold h3X; have := y.isLt; omega
    unfold comm
    rw [h3_mul_x, h3_mul_x, h3_mul_x, h3_inv_x, h3_inv_x]; omega
  have hcY : h3Y (comm H3 x y) = 0 := by
    have hx : h3Y x < 3 := by unfold h3Y; omega
    have hy : h3Y y < 3 := by unfold h3Y; omega
    unfold comm
    rw [h3_mul_y, h3_mul_y, h3_mul_y, h3_inv_y, h3_inv_y]; omega
  change h3Pack (h3X (comm H3 x y) + h3X w) (h3Y (comm H3 x y) + h3Y w)
           (h3Z (comm H3 x y) + h3Z w + h3X (comm H3 x y) * h3Y w) =
         h3Pack (h3X w + h3X (comm H3 x y)) (h3Y w + h3Y (comm H3 x y))
           (h3Z w + h3Z (comm H3 x y) + h3X w * h3Y (comm H3 x y))
  rw [hcX, hcY]
  apply h3Pack_eq <;> omega

theorem H3_has_sqrt : ∀ x : Fin 27, ∃ u : Fin 27, H3.mul u u = x := by
  intro x
  refine ⟨H3.mul x x, ?_⟩
  have hx : h3X x < 3 := by unfold h3X; have := x.isLt; omega
  have hy : h3Y x < 3 := by unfold h3Y; omega
  have hz : h3Z x < 3 := by unfold h3Z; omega
  refine Eq.trans ?_ (h3Pack_eta x)
  rw [← h3Pack_eta (H3.mul (H3.mul x x) (H3.mul x x)),
      h3_mul_x, h3_mul_y, h3_mul_z, h3_mul_x, h3_mul_y, h3_mul_z]
  apply h3Pack_eq
  · omega
  · omega
  · have h1 : h3X x = 0 ∨ h3X x = 1 ∨ h3X x = 2 := by omega
    have h2 : h3Y x = 0 ∨ h3Y x = 1 ∨ h3Y x = 2 := by omega
    have h3 : h3Z x = 0 ∨ h3Z x = 1 ∨ h3Z x = 2 := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
      simp [h1, h2, h3]

/-- Zero-loss exact equivalence for `H_3` (order 27): `H_3` and its abelian Baer group
    `baerAbelianFull H3 ...` have IDENTICAL `r_k` for EVERY `k : Nat`! -/
theorem H3_baer_exactMax_iff (k M : Nat) :
    KAPExactMax H3 k M ↔ KAPExactMax (baerAbelianFull H3 H3_isClass2Nilpotent H3_has_sqrt) k M :=
  odd_class2_full_baer_exactMax_iff H3 H3_isClass2Nilpotent H3_has_sqrt k M

/-! ### Even-Order Heisenberg Instantiation on `Order64Abelian.H4` (Order `64`) -/

private def h4X' (a : Fin 64) : Nat := a.val / 16
private def h4Y' (a : Fin 64) : Nat := (a.val / 4) % 4
private def h4Z' (a : Fin 64) : Nat := a.val % 4

private theorem h4_mul_val (a b : Fin 64) :
    (H4.mul a b).val =
      16 * ((h4X' a + h4X' b) % 4) + 4 * ((h4Y' a + h4Y' b) % 4) +
      (h4Z' a + h4Z' b + h4X' a * h4Y' b) % 4 := rfl

private theorem h4_inv_val (a : Fin 64) :
    (H4.inv a).val =
      16 * ((4 - h4X' a) % 4) + 4 * ((4 - h4Y' a) % 4) +
      (4 - (h4Z' a + (4 - h4X' a) * h4Y' a) % 4) % 4 := rfl

private theorem h4_mul_x (a b : Fin 64) : h4X' (H4.mul a b) = (h4X' a + h4X' b) % 4 := by
  change (H4.mul a b).val / 16 = (h4X' a + h4X' b) % 4
  rw [h4_mul_val]; omega

private theorem h4_mul_y (a b : Fin 64) : h4Y' (H4.mul a b) = (h4Y' a + h4Y' b) % 4 := by
  change ((H4.mul a b).val / 4) % 4 = (h4Y' a + h4Y' b) % 4
  rw [h4_mul_val]; omega

private theorem h4_inv_x (a : Fin 64) : h4X' (H4.inv a) = (4 - h4X' a) % 4 := by
  change (H4.inv a).val / 16 = (4 - h4X' a) % 4
  rw [h4_inv_val]; omega

private theorem h4_inv_y (a : Fin 64) : h4Y' (H4.inv a) = (4 - h4Y' a) % 4 := by
  change ((H4.inv a).val / 4) % 4 = (4 - h4Y' a) % 4
  rw [h4_inv_val]; omega

private theorem h4_central_iff (z : Fin 64) :
    IsCentral H4 z ↔ h4X' z = 0 ∧ h4Y' z = 0 := by
  constructor
  · intro hz
    have h1 := congrArg Fin.val (hz ⟨4, by decide⟩)
    have h2 := congrArg Fin.val (hz ⟨16, by decide⟩)
    rw [h4_mul_val, h4_mul_val] at h1 h2
    have hx : h4X' z < 4 := by unfold h4X'; have := z.isLt; omega
    have hy : h4Y' z < 4 := by unfold h4Y'; omega
    have hz' : h4Z' z < 4 := by unfold h4Z'; omega
    change 16 * ((h4X' z + 0) % 4) + 4 * ((h4Y' z + 1) % 4) + (h4Z' z + 0 + h4X' z * 1) % 4 =
           16 * ((0 + h4X' z) % 4) + 4 * ((1 + h4Y' z) % 4) + (0 + h4Z' z + 0 * h4Y' z) % 4 at h1
    change 16 * ((h4X' z + 1) % 4) + 4 * ((h4Y' z + 0) % 4) + (h4Z' z + 0 + h4X' z * 0) % 4 =
           16 * ((1 + h4X' z) % 4) + 4 * ((0 + h4Y' z) % 4) + (0 + h4Z' z + 1 * h4Y' z) % 4 at h2
    omega
  · rintro ⟨hx0, hy0⟩ w
    apply Fin.ext
    rw [h4_mul_val, h4_mul_val, hx0, hy0]
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_comm (h4Z' z)]

theorem H4_nonAbelian : ¬ IsAbelian H4 := by
  intro h
  have := h ⟨16, by decide⟩ ⟨4, by decide⟩
  cases this

theorem H4_isClass2Nilpotent : IsClass2Nilpotent H4 := by
  intro x y
  rw [h4_central_iff]
  unfold comm
  have hxx : h4X' x < 4 := by unfold h4X'; have := x.isLt; omega
  have hxy : h4X' y < 4 := by unfold h4X'; have := y.isLt; omega
  have hyx : h4Y' x < 4 := by unfold h4Y'; omega
  have hyy : h4Y' y < 4 := by unfold h4Y'; omega
  rw [h4_mul_x, h4_mul_x, h4_mul_x, h4_inv_x, h4_inv_x,
      h4_mul_y, h4_mul_y, h4_mul_y, h4_inv_y, h4_inv_y]
  omega

theorem H4_inH0_iff (a : Fin 64) :
    inH0 H4 a = true ↔ h4X' a % 2 = 0 ∧ h4Y' a % 2 = 0 := by
  rw [inH0_iff]
  have haX : h4X' a < 4 := by unfold h4X'; have := a.isLt; omega
  have haY : h4Y' a < 4 := by unfold h4Y'; omega
  have haZ : h4Z' a < 4 := by unfold h4Z'; omega
  constructor
  · rintro ⟨u, z, hz, haEq⟩
    obtain ⟨hzX, hzY⟩ := (h4_central_iff z).mp hz
    have hX := congrArg h4X' haEq
    have hY := congrArg h4Y' haEq
    rw [h4_mul_x, h4_mul_x, hzX] at hX
    rw [h4_mul_y, h4_mul_y, hzY] at hY
    omega
  · rintro ⟨hx2, hy2⟩
    let ux := h4X' a / 2
    let uy := h4Y' a / 2
    let u : Fin 64 := ⟨16 * ux + 4 * uy, by omega⟩
    let zz := (4 + h4Z' a - (ux * uy) % 4) % 4
    let z : Fin 64 := ⟨zz, by omega⟩
    refine ⟨u, z, (h4_central_iff z).mpr ⟨by unfold h4X' z; dsimp only; omega,
                                          by unfold h4Y' z; dsimp only; omega⟩, ?_⟩
    apply Fin.ext
    rw [h4_mul_val, h4_mul_x, h4_mul_y]
    have huX : h4X' u = ux := by unfold h4X' u; dsimp only; omega
    have huY : h4Y' u = uy := by unfold h4Y' u; dsimp only; omega
    have huZ : h4Z' u = 0 := by unfold h4Z' u; dsimp only; omega
    have hzX : h4X' z = 0 := by unfold h4X' z; dsimp only; omega
    have hzY : h4Y' z = 0 := by unfold h4Y' z; dsimp only; omega
    have hzZ : h4Z' z = zz := by unfold h4Z' z; dsimp only; omega
    have hu2Z : h4Z' (H4.mul u u) = (ux * uy) % 4 := by
      unfold h4Z'; rw [h4_mul_val, huX, huY, huZ]; omega
    rw [huX, huY, hzX, hzY, hzZ, hu2Z]
    have ha_decomp : a.val = 16 * h4X' a + 4 * h4Y' a + h4Z' a := by
      unfold h4X' h4Y' h4Z'; omega
    dsimp only [ux, uy, zz] at ha_decomp ⊢
    omega

theorem H4_sabatini_card_eq_16 : (h0List H4).length = 16 := by
  have heq : h0List H4 = (List.finRange 64).filter (fun a => decide (h4X' a % 2 = 0 ∧ h4Y' a % 2 = 0)) := by
    unfold h0List
    apply List.filter_congr
    intro a _
    cases h : inH0 H4 a
    · have hf : ¬ (h4X' a % 2 = 0 ∧ h4Y' a % 2 = 0) := fun hp => by
        have := (H4_inH0_iff a).mpr hp; rw [h] at this; cases this
      simp [hf]
    · have ht : h4X' a % 2 = 0 ∧ h4Y' a % 2 = 0 := (H4_inH0_iff a).mp h
      simp [ht]
  rw [heq]; decide

theorem H4_sabatini_abelian_transfer (k M : Nat)
    (hAb : KAPUpperBound (sabatiniBaerAbelian H4 H4_isClass2Nilpotent) k M) :
    ∀ S : Fin 64 → Bool, KAPFree H4 k S → subsetCard S ≤ 4 * M := by
  intro S hfree
  have h := sabatini_class2_abelian_density_transfer H4 H4_isClass2Nilpotent k M hAb S hfree
  rw [H4_sabatini_card_eq_16] at h
  omega

/-- Symmetric group `S_3` (order `6`, non-nilpotent): `a = 3*s + r` (`s ∈ {0,1}`, `r ∈ {0,1,2}`),
    representing `ρ^r σ^s` with `σ ρ = ρ^2 σ`. -/
def S3 : FinGroup 6 where
  mul a b :=
    let sa := a.val / 3; let ra := a.val % 3
    let sb := b.val / 3; let rb := b.val % 3
    let s := (sa + sb) % 2
    let r := (ra + (if sa = 0 then rb else (3 - rb) % 3)) % 3
    ⟨s * 3 + r, by omega⟩
  one := ⟨0, by decide⟩
  inv a :=
    let sa := a.val / 3; let ra := a.val % 3
    if sa = 0 then ⟨(3 - ra) % 3, by omega⟩ else a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Negative tamper control: `S_3` (order 6) is NOT class-2 nilpotent (`[σ, ρ] = ρ^2 ∉ Z(S_3)`),
    confirming that class-2 nilpotency is a genuine, non-vacuous hypothesis! -/
theorem tamper_S3_not_class2 : ¬ IsClass2Nilpotent S3 := by
  intro hc2
  have h := hc2 ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
  cases h

end SabatiniEvenBaerTransfer
