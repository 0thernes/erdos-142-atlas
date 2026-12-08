import Neon4Erdos142.Order64Abelian

/-!
# Universal Algebraic Upper Bound for Finite Abelian Exponent-4 Groups & Closure of `Z_4^3`

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(axioms strictly within `[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of a pure, zero-search
group-theoretic theorem closing the 8th of 11 order-64 abelian groups (`Z_4^3 = 36`) in
P1 Proposition 5.21 (`Order64Abelian.Z4xZ4xZ4`):

**Theorem (`exponent4_abelian_upper`):**
Let `G : FinGroup n` be ANY finite abelian group of exponent dividing `4`
(`∀ a b, G.mul a b = G.mul b a` and `∀ g, g^4 = 1`), and let `|G[2]|` be the number of
elements `h ∈ G` with `h^2 = 1`. Then EVERY 4-distinct-term AP-free subset `S ⊆ G` satisfies:

  `2 * |S| ≤ |G| + |G[2]|`

*Proof idea (zero search, pure double-counting):*
Partition `G` into the fibers `F_s = {x ∈ G : x^2 = s}` of the squaring homomorphism `x ↦ x^2`.
Every nonempty fiber `F_s` is a coset of `G[2]` of size `|G[2]|`. If two distinct fibers
`F_{s1}, F_{s2}` (`s1 ≠ s2`) BOTH contain strictly more than half their elements in `S`, then
setting `u = s2 * s1⁻¹ ∈ G[2] \ {1}`, the fixed-point-free involution `x ↦ x * u` on each
fiber forces a `u`-pair `{x, x*u} ⊆ S ∩ F_{s1}` and `{y, y*u} ⊆ S ∩ F_{s2}` by double counting;
taking step `g = y * x⁻¹` satisfies `g^2 = u`, producing the 4-distinct-term AP
`{x, y, x*u, y*u} ⊆ S`, contradiction! Hence at most one fiber exceeds `|F_s|/2` (contributing
extra excess at most `|G[2]|`), yielding `2 * |S| ≤ |G| + |G[2]|`.

**Immediate zero-search corollaries:**
- `exact_Z4xZ4xZ4 : Z4xZ4xZ4.ExactMax 36` (`(64 + 8) / 2 = 36`, closing order-64 abelian group #8/11!)
- `upper_Z4xZ4_algebraic : Z4xZ4.UpperBound 10` (`(16 + 4) / 2 = 10`, zero refutation tree!)
- `upper_Z4_algebraic : Z4.UpperBound 3` (`(4 + 2) / 2 = 3`)
- `upper_Z2_6_algebraic : Z2_6.UpperBound 64` (`(64 + 64) / 2 = 64`)
- `upper_Z2_4xZ4_algebraic : Z2_4xZ4.UpperBound 48` (`(64 + 32) / 2 = 48`)
- `upper_Z2_2xZ4_2_algebraic : Z2_2xZ4_2.UpperBound 40` (`(64 + 16) / 2 = 40`)
- `upper_Z4_4_136 : (prodGroup Z4 Z4xZ4xZ4 (by decide)).UpperBound 136` (`(256 + 16) / 2 = 136`, order 256!)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000

namespace Exponent4GroupBound

open Order64Abelian

/-! ## Section 1. Algebraic Helpers on Abelian `FinGroup n` -/

private theorem mul_right_cancel {n : Nat} (G : FinGroup n) {a b c : Fin n}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun z => G.mul z (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem inv_unique {n : Nat} (G : FinGroup n) {a b : Fin n}
    (h : G.mul a b = G.one) : b = G.inv a :=
  G.mul_left_cancel (by rw [h, G.mul_inv])

private theorem inv_mul_eq {n : Nat} (G : FinGroup n) (hcomm : ∀ a b, G.mul a b = G.mul b a)
    (a b : Fin n) : G.inv (G.mul a b) = G.mul (G.inv a) (G.inv b) := by
  symm
  apply inv_unique G
  calc G.mul (G.mul a b) (G.mul (G.inv a) (G.inv b))
      = G.mul a (G.mul b (G.mul (G.inv a) (G.inv b))) := G.mul_assoc _ _ _
    _ = G.mul a (G.mul (G.inv a) (G.mul b (G.inv b))) := by
        rw [← G.mul_assoc b (G.inv a), hcomm b (G.inv a), G.mul_assoc]
    _ = G.mul a (G.mul (G.inv a) G.one) := by rw [G.mul_inv]
    _ = G.one := by rw [G.mul_one, G.mul_inv]

private theorem sq_mul {n : Nat} (G : FinGroup n) (hcomm : ∀ a b, G.mul a b = G.mul b a)
    (a b : Fin n) :
    G.mul (G.mul a b) (G.mul a b) = G.mul (G.mul a a) (G.mul b b) := by
  calc G.mul (G.mul a b) (G.mul a b)
      = G.mul a (G.mul b (G.mul a b)) := G.mul_assoc _ _ _
    _ = G.mul a (G.mul (G.mul b a) b) := by rw [← G.mul_assoc b a b]
    _ = G.mul a (G.mul (G.mul a b) b) := by rw [hcomm b a]
    _ = G.mul a (G.mul a (G.mul b b)) := by rw [G.mul_assoc a b b]
    _ = G.mul (G.mul a a) (G.mul b b) := (G.mul_assoc _ _ _).symm

private theorem sq_inv {n : Nat} (G : FinGroup n) (hcomm : ∀ a b, G.mul a b = G.mul b a)
    (a : Fin n) :
    G.mul (G.inv a) (G.inv a) = G.inv (G.mul a a) :=
  (inv_mul_eq G hcomm a a).symm

/-! ## Section 2. Squaring Fibers, 2-Torsion Subgroup, and Double-Counting -/

/-- Elements of `G` with `x^2 = s`. -/
def fiber {n : Nat} (G : FinGroup n) (s : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun x => G.mul x x == s)

/-- Number of elements in `S ∩ fiber G s`. -/
def fiberCard {n : Nat} (G : FinGroup n) (S : Fin n → Bool) (s : Fin n) : Nat :=
  ((fiber G s).filter S).length

/-- Size of the 2-torsion subgroup `G[2] = {h ∈ G : h^2 = 1}`. -/
def torsion2Card {n : Nat} (G : FinGroup n) : Nat :=
  (fiber G G.one).length

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

/-- Every nonempty squaring fiber has size `≤ |G[2]|` (in fact equal to `|G[2]|`). -/
theorem fiber_len_le_torsion2 {n : Nat} (G : FinGroup n)
    (hcomm : ∀ a b, G.mul a b = G.mul b a) (s : Fin n) :
    (fiber G s).length ≤ torsion2Card G := by
  cases hf : fiber G s with
  | nil => simp
  | cons x0 _ =>
    have hx0_mem : x0 ∈ fiber G s := by rw [hf]; exact List.mem_cons_self
    have hx0_sq : G.mul x0 x0 = s := beq_iff_eq.mp (List.mem_filter.mp hx0_mem).2
    let shift : Fin n → Fin n := fun x => G.mul x (G.inv x0)
    have hinj : ∀ a b, shift a = shift b → a = b := fun a b h => mul_right_cancel G h
    have hnd : ((fiber G s).map shift).Nodup :=
      nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange n))
    have hsub : (fiber G s).map shift ⊆ fiber G G.one := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx_sq : G.mul x x = s := beq_iff_eq.mp (List.mem_filter.mp hx).2
      refine List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr ?_⟩
      change G.mul (G.mul x (G.inv x0)) (G.mul x (G.inv x0)) = G.one
      rw [sq_mul G hcomm, sq_inv G hcomm, hx_sq, hx0_sq, G.mul_inv]
    have hle := hnd.length_le_of_subset hsub
    rw [List.length_map] at hle
    simpa [hf, torsion2Card] using hle

/-- Constructive double-counting on an involution `x ↦ x * u` acting on `fiber G s`:
    if `2 * fiberCard G S s > (fiber G s).length`, there exists `x ∈ fiber G s`
    with `S x = true ∧ S (G.mul x u) = true`. -/
theorem exists_pair_of_heavy_fiber {n : Nat} (G : FinGroup n)
    (hcomm : ∀ a b, G.mul a b = G.mul b a) (S : Fin n → Bool)
    (s u : Fin n) (hu2 : G.mul u u = G.one)
    (hheavy : (fiber G s).length < 2 * fiberCard G S s) :
    ∃ x ∈ fiber G s, S x = true ∧ S (G.mul x u) = true := by
  let p : Fin n → Bool := fun x => S x && S (G.mul x u)
  cases hfilt : (fiber G s).filter p with
  | cons x _ =>
    have hx := List.mem_filter.mp (by rw [hfilt]; exact List.mem_cons_self)
    have hp : S x = true ∧ S (G.mul x u) = true := Bool.and_eq_true _ _ |>.mp hx.2
    exact ⟨x, hx.1, hp.1, hp.2⟩
  | nil =>
    exfalso
    have hnopair : ∀ x ∈ fiber G s, !(S x && S (G.mul x u)) = true := by
      intro x hx
      cases hpx : p x
      · dsimp only [p] at hpx; rw [hpx]; rfl
      · have hmem : x ∈ (fiber G s).filter p := List.mem_filter.mpr ⟨hx, hpx⟩
        rw [hfilt] at hmem; cases hmem
    -- Bijection `x ↦ x * u` permutes `fiber G s`, so `filter (S ∘ mul u)` has length `fiberCard G S s`!
    let f : Fin n → Fin n := fun x => G.mul x u
    have hinj : ∀ a b, f a = f b → a = b := fun a b h => mul_right_cancel G h
    have hnd1 : ((fiber G s).map f).Nodup :=
      nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange n))
    have hnd2 : (fiber G s).Nodup := nodup_filter _ _ (List.nodup_finRange n)
    have hsub1 : (fiber G s).map f ⊆ fiber G s := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx_sq : G.mul x x = s := beq_iff_eq.mp (List.mem_filter.mp hx).2
      refine List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr ?_⟩
      change G.mul (G.mul x u) (G.mul x u) = s
      rw [sq_mul G hcomm, hx_sq, hu2, G.mul_one]
    have hsub2 : fiber G s ⊆ (fiber G s).map f := by
      intro y hy
      have hy_sq : G.mul y y = s := beq_iff_eq.mp (List.mem_filter.mp hy).2
      refine List.mem_map.mpr ⟨G.mul y u, ?_, ?_⟩
      · refine List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr ?_⟩
        rw [sq_mul G hcomm, hy_sq, hu2, G.mul_one]
      · change G.mul (G.mul y u) u = y
        rw [G.mul_assoc, hu2, G.mul_one]
    have hperm : ((fiber G s).map f).Perm (fiber G s) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun y => ⟨fun h => hsub1 h, fun h => hsub2 h⟩
    have hshift_eq : ((fiber G s).filter (fun x => S (G.mul x u))).length = fiberCard G S s := by
      have hlen := (hperm.filter S).length_eq
      rw [List.filter_map, List.length_map] at hlen
      exact hlen
    have hsum_le : ∀ l : List (Fin n),
        (∀ x ∈ l, !(S x && S (G.mul x u)) = true) →
        (l.filter S).length + (l.filter (fun x => S (G.mul x u))).length ≤ l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hno
        have ha := hno a List.mem_cons_self
        have has := ih (fun x hx => hno x (List.mem_cons_of_mem a hx))
        simp only [List.filter_cons, List.length_cons]
        cases h1 : S a <;> cases h2 : S (G.mul a u)
        · simp; omega
        · simp; omega
        · simp; omega
        · rw [h1, h2] at ha; cases ha
    have hbound := hsum_le (fiber G s) hnopair
    rw [hshift_eq] at hbound
    change fiberCard G S s + fiberCard G S s ≤ (fiber G s).length at hbound
    omega

/-- **Key Structural Lemma**: In any finite abelian group of exponent dividing 4, a 4-AP-free
    subset `S` has AT MOST ONE squaring fiber `s` with `2 * |S ∩ F_s| > |F_s|`. -/
theorem at_most_one_heavy_fiber {n : Nat} (G : FinGroup n)
    (hcomm : ∀ a b, G.mul a b = G.mul b a)
    (hexp4 : ∀ g, G.mul (G.mul (G.mul g g) g) g = G.one)
    {S : Fin n → Bool} (hfree : G.AP4Free S)
    {s1 s2 : Fin n}
    (h1 : (fiber G s1).length < 2 * fiberCard G S s1)
    (h2 : (fiber G s2).length < 2 * fiberCard G S s2) :
    s1 = s2 := by
  by_cases heq : s1 = s2
  · exact heq
  · exfalso
    -- Both fibers are nonempty (else `fiberCard = 0` contradicts `< 0`), giving `x0^2 = s1, y0^2 = s2`.
    have hne1 : fiber G s1 ≠ [] := by
      intro hemp; unfold fiberCard at h1; rw [hemp] at h1; simp at h1
    have hne2 : fiber G s2 ≠ [] := by
      intro hemp; unfold fiberCard at h2; rw [hemp] at h2; simp at h2
    cases hf1 : fiber G s1 with
    | nil => exact hne1 hf1
    | cons x0 _ =>
      cases hf2 : fiber G s2 with
      | nil => exact hne2 hf2
      | cons y0 _ =>
        have hx0_mem : x0 ∈ fiber G s1 := by rw [hf1]; exact List.mem_cons_self
        have hy0_mem : y0 ∈ fiber G s2 := by rw [hf2]; exact List.mem_cons_self
        have hx0_sq : G.mul x0 x0 = s1 := beq_iff_eq.mp (List.mem_filter.mp hx0_mem).2
        have hy0_sq : G.mul y0 y0 = s2 := beq_iff_eq.mp (List.mem_filter.mp hy0_mem).2
        let u : Fin n := G.mul s2 (G.inv s1)
        have hu_ne1 : u ≠ G.one := by
          intro hu1
          have : s2 = s1 := by
            have := congrArg (fun z => G.mul z s1) hu1
            dsimp only [u] at this
            rw [G.mul_assoc, G.inv_mul, G.mul_one, G.one_mul] at this
            exact this
          exact heq this.symm
        have hu2 : G.mul u u = G.one := by
          let d := G.mul y0 (G.inv x0)
          have hdsq : G.mul d d = u := by
            change G.mul (G.mul y0 (G.inv x0)) (G.mul y0 (G.inv x0)) = G.mul s2 (G.inv s1)
            rw [sq_mul G hcomm, sq_inv G hcomm, hx0_sq, hy0_sq]
          rw [← hdsq]
          have h4 := hexp4 d
          rw [G.mul_assoc (G.mul d d) d d] at h4
          exact h4
        obtain ⟨x, hxF, hSx, hSxu⟩ := exists_pair_of_heavy_fiber G hcomm S s1 u hu2 h1
        obtain ⟨y, hyF, hSy, hSyu⟩ := exists_pair_of_heavy_fiber G hcomm S s2 u hu2 h2
        have hx_sq : G.mul x x = s1 := beq_iff_eq.mp (List.mem_filter.mp hxF).2
        have hy_sq : G.mul y y = s2 := beq_iff_eq.mp (List.mem_filter.mp hyF).2
        let g : Fin n := G.mul y (G.inv x)
        have ht1 : G.mul x g = y := by
          change G.mul x (G.mul y (G.inv x)) = y
          rw [hcomm y (G.inv x), ← G.mul_assoc, G.mul_inv, G.one_mul]
        have hgsq : G.mul g g = u := by
          change G.mul (G.mul y (G.inv x)) (G.mul y (G.inv x)) = G.mul s2 (G.inv s1)
          rw [sq_mul G hcomm, sq_inv G hcomm, hx_sq, hy_sq]
        have ht2 : G.mul (G.mul x g) g = G.mul x u := by
          rw [G.mul_assoc, hgsq]
        have ht3 : G.mul (G.mul (G.mul x g) g) g = G.mul y u := by
          rw [ht2, hcomm x u, G.mul_assoc, ht1, hcomm u y]
        -- Pairwise distinctness via squaring fibers (`s1 ≠ s2`) and `u ≠ 1`!
        have hxu_sq : G.mul (G.mul x u) (G.mul x u) = s1 := by
          rw [sq_mul G hcomm, hx_sq, hu2, G.mul_one]
        have hyu_sq : G.mul (G.mul y u) (G.mul y u) = s2 := by
          rw [sq_mul G hcomm, hy_sq, hu2, G.mul_one]
        have d01 : x ≠ y := fun h => heq (by rw [← hx_sq, h, hy_sq])
        have d02 : x ≠ G.mul x u := fun h =>
          hu_ne1 (G.mul_left_cancel (by rw [G.mul_one]; exact h.symm))
        have d03 : x ≠ G.mul y u := fun h => heq (by rw [← hx_sq, h, hyu_sq])
        have d12 : y ≠ G.mul x u := fun h => by
          have hs : s2 = s1 := by rw [← hy_sq, h, hxu_sq]
          exact heq hs.symm
        have d13 : y ≠ G.mul y u := fun h =>
          hu_ne1 (G.mul_left_cancel (by rw [G.mul_one]; exact h.symm))
        have d23 : G.mul x u ≠ G.mul y u := fun h => heq (by rw [← hxu_sq, h, hyu_sq])
        apply hfree
        refine ⟨x, g, hSx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ht1]; exact hSy
        · rw [ht2]; exact hSxu
        · rw [ht3]; exact hSyu
        · rw [ht1]; exact d01
        · rw [ht2]; exact d02
        · rw [ht3]; exact d03
        · rw [ht2, ht1]; exact d12
        · rw [ht3, ht1]; exact d13
        · rw [ht3, ht2]; exact d23

/-! ## Section 3. Partition Summation & Master Theorem `2 * |S| ≤ |G| + |G[2]|` -/

private def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

private theorem sumList_filter_eq {α : Type} [BEq α] [LawfulBEq α]
    (vals : List α) (hnd : vals.Nodup)
    (key : α → α) (hmem : ∀ x ∈ vals, key x ∈ vals) :
    ∀ l : List α, (∀ x ∈ l, x ∈ vals) →
      sumList (fun s => (l.filter (fun x => key x == s)).length) vals = l.length := by
  intro l
  induction l with
  | nil =>
    intro _
    have hz : ∀ vs : List α, sumList (fun _ => 0) vs = 0 := by
      intro vs; induction vs with | nil => rfl | cons _ xs ih => simp [sumList, ih]
    simpa using hz vals
  | cons a as ih =>
    intro hsub
    have ha_in : key a ∈ vals := hmem a (hsub a List.mem_cons_self)
    have hstep : ∀ vs : List α, vs.Nodup →
        sumList (fun s => ((a :: as).filter (fun x => key x == s)).length) vs =
        sumList (fun s => (as.filter (fun x => key x == s)).length) vs +
        (if key a ∈ vs then 1 else 0) := by
      intro vs
      induction vs with
      | nil => intro _; simp [sumList]
      | cons v vs' ihv =>
        intro hndv
        rw [List.nodup_cons] at hndv
        have hrec := ihv hndv.2
        simp only [sumList]
        rw [hrec]
        simp only [List.filter_cons]
        by_cases hka : key a = v
        · subst hka
          have hnot : ¬ (key a ∈ vs') := hndv.1
          have hmem1 : key a ∈ key a :: vs' := List.mem_cons_self
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, hnot, hmem1]
          omega
        · have hbeq : (key a == v) = false := beq_false_of_ne hka
          have hiff : (key a ∈ v :: vs') ↔ (key a ∈ vs') := by
            simp only [List.mem_cons, hka, false_or]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hiff]
          omega
    rw [hstep vals hnd]
    simp only [ha_in, ↓reduceIte]
    rw [ih (fun x hx => hsub x (List.mem_cons_of_mem a hx))]
    simp

private theorem sum_heavy_bound {α : Type} (f g : α → Nat) (M : Nat) :
    ∀ l : List α, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, g x < 2 * f x → g y < 2 * f y → x = y) →
      (∀ x ∈ l, f x ≤ g x) →
      (∀ x ∈ l, g x ≤ M) →
      2 * sumList f l ≤ sumList g l + M := by
  intro l
  induction l with
  | nil => intro _ _ _ _; simp [sumList]
  | cons a as ih =>
    intro hnd huniq hfg hgM
    rw [List.nodup_cons] at hnd
    simp only [sumList]
    by_cases hha : g a < 2 * f a
    · -- `a` is the unique heavy fiber: every `y ∈ as` satisfies `2 * f y ≤ g y`!
      have hrest_light : ∀ y ∈ as, 2 * f y ≤ g y := by
        intro y hy
        by_cases hhy : g y < 2 * f y
        · exfalso
          have heq := huniq a List.mem_cons_self y (List.mem_cons_of_mem a hy) hha hhy
          exact hnd.1 (heq ▸ hy)
        · omega
      have hsum_light : ∀ xs : List α, (∀ y ∈ xs, 2 * f y ≤ g y) → 2 * sumList f xs ≤ sumList g xs := by
        intro xs
        induction xs with
        | nil => intro _; simp [sumList]
        | cons b bs ihb =>
          intro hlt
          simp only [sumList]
          have hb := hlt b List.mem_cons_self
          have hbs := ihb (fun y hy => hlt y (List.mem_cons_of_mem b hy))
          omega
      have h1 := hsum_light as hrest_light
      have h2 := hfg a List.mem_cons_self
      have h3 := hgM a List.mem_cons_self
      omega
    · have hrec := ih hnd.2
        (fun x hx y hy => huniq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
        (fun x hx => hfg x (List.mem_cons_of_mem a hx))
        (fun x hx => hgM x (List.mem_cons_of_mem a hx))
      omega

/-- **UNIVERSAL ALGEBRAIC UPPER BOUND FOR EXPONENT-4 ABELIAN GROUPS (`exponent4_abelian_upper`)**:
    For EVERY finite abelian group `G : FinGroup n` of exponent dividing `4`,
    EVERY 4-AP-free subset `S ⊆ G` satisfies `2 * subsetCard S ≤ n + torsion2Card G`!
    Zero search, zero `Classical.choice` (`[propext, Quot.sound]` only). -/
theorem exponent4_abelian_upper {n : Nat} (G : FinGroup n)
    (hcomm : ∀ a b, G.mul a b = G.mul b a)
    (hexp4 : ∀ g, G.mul (G.mul (G.mul g g) g) g = G.one)
    (S : Fin n → Bool) (hfree : G.AP4Free S) :
    2 * subsetCard S ≤ n + torsion2Card G := by
  have hsumG : sumList (fun s => (fiber G s).length) (List.finRange n) = n := by
    have h := sumList_filter_eq (List.finRange n) (List.nodup_finRange n)
      (fun x => G.mul x x) (fun _ _ => List.mem_finRange _) (List.finRange n) (fun _ hx => hx)
    simpa [fiber] using h
  have hsumS : sumList (fun s => fiberCard G S s) (List.finRange n) = subsetCard S := by
    have h := sumList_filter_eq (List.finRange n) (List.nodup_finRange n)
      (fun x => G.mul x x) (fun _ _ => List.mem_finRange _) ((List.finRange n).filter S)
      (fun _ _ => List.mem_finRange _)
    have hcongr : ∀ l : List (Fin n),
        sumList (fun s => (((List.finRange n).filter S).filter (fun x => G.mul x x == s)).length) l =
        sumList (fun s => fiberCard G S s) l := by
      intro l
      induction l with
      | nil => rfl
      | cons s ss ih =>
        simp only [sumList, ih, fiberCard, fiber]
        congr 1
        have hcomm_f : ∀ (m : List (Fin n)) (p q : Fin n → Bool),
            (m.filter p).filter q = (m.filter q).filter p := by
          intro m p q
          induction m with
          | nil => rfl
          | cons z zs ihm =>
            cases hp : p z <;> cases hq : q z <;> simp [hp, hq, ihm]
        rw [hcomm_f]
    rw [hcongr] at h
    exact h
  have hmain := sum_heavy_bound (fun s => fiberCard G S s) (fun s => (fiber G s).length)
    (torsion2Card G) (List.finRange n) (List.nodup_finRange n)
    (fun s1 _ s2 _ h1 h2 => at_most_one_heavy_fiber G hcomm hexp4 hfree h1 h2)
    (fun s _ => List.length_filter_le S (fiber G s))
    (fun s _ => fiber_len_le_torsion2 G hcomm s)
  rw [hsumS, hsumG] at hmain
  exact hmain

/-! ## Section 4. Computable Verifier for Abelian + Exponent-4 Laws & Exact Closure of `Z_4^3`! -/

def checkAbelianExp4 {n : Nat} (G : FinGroup n) : Bool :=
  (List.finRange n).all (fun a => (List.finRange n).all (fun b => G.mul a b == G.mul b a)) &&
  (List.finRange n).all (fun g => G.mul (G.mul (G.mul g g) g) g == G.one)

theorem upper_of_abelianExp4 {n M : Nat} (G : FinGroup n)
    (hchk : checkAbelianExp4 G = true)
    (hM : n + torsion2Card G ≤ 2 * M + 1) :
    G.UpperBound M := by
  unfold checkAbelianExp4 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
  intro S hfree
  have h := exponent4_abelian_upper G
    (fun a b => hchk.1 a (List.mem_finRange a) b (List.mem_finRange b))
    (fun g => hchk.2 g (List.mem_finRange g))
    S hfree
  omega

/-- **ORDER-64 ABELIAN GROUP #8/11 CLOSED IN ZERO SEARCH**:
    `alpha4(Z_4^3) ≤ 36` from `2 * |S| ≤ 64 + 8 = 72`! -/
theorem upper_Z4xZ4xZ4_36 : Z4xZ4xZ4.UpperBound 36 :=
  upper_of_abelianExp4 Z4xZ4xZ4 (by decide) (by decide)

/-- **EXACT TWO-SIDED KERNEL PROOF**: `alpha4(Z_4^3) = 36` (zero search, standard axioms only)! -/
theorem exact_Z4xZ4xZ4 : Z4xZ4xZ4.ExactMax 36 :=
  ⟨lower_Z4xZ4xZ4_36, upper_Z4xZ4xZ4_36⟩

/-- Instant zero-search reproofs of `Z_4 ≤ 3`, `Z_4^2 ≤ 10`, `Z_2^6 ≤ 64`, `Z_2^4 × Z_4 ≤ 48`, `Z_2^2 × Z_4^2 ≤ 40`. -/
theorem upper_Z4_algebraic : Z4.UpperBound 3 :=
  upper_of_abelianExp4 Z4 (by decide) (by decide)

theorem upper_Z4xZ4_algebraic : Z4xZ4.UpperBound 10 :=
  upper_of_abelianExp4 Z4xZ4 (by decide) (by decide)

theorem upper_Z2_6_algebraic : Z2_6.UpperBound 64 :=
  upper_of_abelianExp4 Z2_6 (by decide) (by decide)

theorem upper_Z2_4xZ4_algebraic : Z2_4xZ4.UpperBound 48 :=
  upper_of_abelianExp4 Z2_4xZ4 (by decide) (by decide)

theorem upper_Z2_2xZ4_2_algebraic : Z2_2xZ4_2.UpperBound 40 :=
  upper_of_abelianExp4 Z2_2xZ4_2 (by decide) (by decide)

/-- Order-256 generalization: `Z_4^4` (`|G| = 256, |G[2]| = 16`) satisfies `alpha4(Z_4^4) ≤ 136`! -/
def Z4_4 : FinGroup 256 := prodGroup Z4 Z4xZ4xZ4 (by decide)

theorem upper_Z4_4_136 : Z4_4.UpperBound 136 := by
  have h4c : ∀ a b : Fin 4, Z4.mul a b = Z4.mul b a := by decide
  have h64c : ∀ a b : Fin 64, Z4xZ4xZ4.mul a b = Z4xZ4xZ4.mul b a := by
    have h : ((List.finRange 64).all fun a => (List.finRange 64).all fun b => Z4xZ4xZ4.mul a b == Z4xZ4xZ4.mul b a) = true := by decide
    intro a b; exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a)) b (List.mem_finRange b))
  have hcomm : ∀ a b : Fin 256, Z4_4.mul a b = Z4_4.mul b a := by
    intro a b
    dsimp [Z4_4, prodGroup]
    rw [h4c, h64c]
  have hexp4 : ∀ g : Fin 256, Z4_4.mul (Z4_4.mul (Z4_4.mul g g) g) g = Z4_4.one := by
    have h : ((List.finRange 256).all fun g => Z4_4.mul (Z4_4.mul (Z4_4.mul g g) g) g == Z4_4.one) = true := by decide
    intro g; exact beq_iff_eq.mp (List.all_eq_true.mp h g (List.mem_finRange g))
  intro S hfree
  have h := exponent4_abelian_upper Z4_4 hcomm hexp4 S hfree
  have ht2 : torsion2Card Z4_4 = 16 := by decide
  rw [ht2] at h
  omega

end Exponent4GroupBound
