/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`native_decide`, zero-`Classical.choice` (`[propext, Quot.sound]` only)
Lean 4.35.0 kernel extension of `Order64Abelian.lean` (P1 Proposition 5.21).

Closes both conditional hooks in `Order64Abelian.lean`:
1. `upper_Z32_13 : Z32.UpperBound 13` (parity-coset decomposition into two `Z_16` cosets,
   normalization `0 in E`, affine automorphism canonicalization to 19 `Z_16` orbits of size 7-8,
   and mixed odd-step 4-AP incompatibility refutation of the odd coset):
   - `exact_Z32 : Z32.ExactMax 13`
   - `exact_Z2xZ32 : Z2xZ32.ExactMax 26`  (order-64 abelian group #6/11)
   - `upper_Z64_26 : Z64.UpperBound 26`  (unconditional kernel upper bound on `Z_64`)
2. `upper_Z4xZ8_16 : Z4xZ8.UpperBound 16` (index-2 coset decomposition into two `Z_2 x Z_8`
   cosets, normalization `0 in E`, parity-preserving automorphism canonicalization to 11
   `Z_2 x Z_8` orbits of size 9-10, and mixed odd-step 4-AP incompatibility refutation):
   - `exact_Z4xZ8 : Z4xZ8.ExactMax 16`
   - `exact_Z2xZ4xZ8 : Z2xZ4xZ8.ExactMax 32` (order-64 abelian group #7/11)

Together with `Order64Abelian.lean`, 7 of the 11 abelian groups of order 64 now have
unconditional two-sided kernel-checked exact maxima in zero-Mathlib Lean 4.35.0.
-/

import Order64Abelian

namespace Order64AbelianExt

open Order64Abelian

/-! ### 1. Core `Nodup` Helpers, Bijection Invariance, and Index-2 Coset Splitting -/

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

private theorem subsetCard_comp_bij {n : Nat} (f fInv : Fin n → Fin n)
    (hleft : ∀ x, fInv (f x) = x) (hright : ∀ y, f (fInv y) = y)
    (S : Fin n → Bool) :
    subsetCard (fun x => S (f x)) = subsetCard S := by
  unfold subsetCard
  have hinj : ∀ x1 x2, f x1 = f x2 → x1 = x2 := fun x1 x2 h => by
    have := congrArg fInv h
    rw [hleft, hleft] at this
    exact this
  let L1 := ((List.finRange n).filter (fun x => S (f x))).map f
  let L2 := (List.finRange n).filter S
  have hnod1 : L1.Nodup :=
    nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange n))
  have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange n)
  have hsub1 : ∀ y ∈ L1, y ∈ L2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨List.mem_finRange (f x), (List.mem_filter.mp hx).2⟩
  have hsub2 : ∀ y ∈ L2, y ∈ L1 := by
    intro y hy
    refine List.mem_map.mpr ⟨fInv y, ?_, hright y⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange (fInv y), by rw [hright y]; exact (List.mem_filter.mp hy).2⟩
  have hlen : L1.length = L2.length :=
    Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
  simpa [L1, L2, List.length_map] using hlen

private theorem ap4Free_comp_equiv {n : Nat} (G : FinGroup n)
    (f fInv : Fin n → Fin n)
    (hleft : ∀ x, fInv (f x) = x) (hright : ∀ y, f (fInv y) = y)
    (hpres : ∀ a g : Fin n, ∃ g' : Fin n,
      f (G.mul a g) = G.mul (f a) g' ∧
      f (G.mul (G.mul a g) g) = G.mul (G.mul (f a) g') g' ∧
      f (G.mul (G.mul (G.mul a g) g) g) = G.mul (G.mul (G.mul (f a) g') g') g')
    {S : Fin n → Bool} (hfree : G.AP4Free S) :
    G.AP4Free (fun x => S (f x)) ∧ subsetCard (fun x => S (f x)) = subsetCard S := by
  have hinj : ∀ x1 x2, f x1 = f x2 → x1 = x2 := fun x1 x2 h => by
    have := congrArg fInv h
    rw [hleft, hleft] at this
    exact this
  refine ⟨?_, subsetCard_comp_bij f fInv hleft hright S⟩
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  obtain ⟨g', ht1, ht2, ht3⟩ := hpres a g
  apply hfree
  refine ⟨f a, g', m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht1]; exact m1
  · rw [← ht2]; exact m2
  · rw [← ht3]; exact m3
  · intro h; exact d01 (hinj _ _ (h.trans ht1.symm))
  · intro h; exact d02 (hinj _ _ (h.trans ht2.symm))
  · intro h; exact d03 (hinj _ _ (h.trans ht3.symm))
  · intro h; exact d12 (hinj _ _ (ht1.trans (h.trans ht2.symm)))
  · intro h; exact d13 (hinj _ _ (ht1.trans (h.trans ht3.symm)))
  · intro h; exact d23 (hinj _ _ (ht2.trans (h.trans ht3.symm)))

private theorem card_split_32 (e o : Fin 16 → Fin 32)
    (he_inj : ∀ x y, e x = e y → x = y)
    (ho_inj : ∀ x y, o x = o y → x = y)
    (hdisj : ∀ x y, e x ≠ o y)
    (hcover : ∀ z : Fin 32, (∃ x, e x = z) ∨ (∃ x, o x = z))
    (S : Fin 32 → Bool) :
    subsetCard S = subsetCard (fun x => S (e x)) + subsetCard (fun x => S (o x)) := by
  unfold subsetCard
  let Le := ((List.finRange 16).filter (fun x => S (e x))).map e
  let Lo := ((List.finRange 16).filter (fun x => S (o x))).map o
  let L1 := Le ++ Lo
  let L2 := (List.finRange 32).filter S
  have hnodE : Le.Nodup := nodup_map_inj he_inj _ (nodup_filter _ _ (List.nodup_finRange 16))
  have hnodO : Lo.Nodup := nodup_map_inj ho_inj _ (nodup_filter _ _ (List.nodup_finRange 16))
  have hnod1 : L1.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodE, hnodO, fun z hzE w hzO hzw => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hzE
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hzO
    exact hdisj x y hzw
  have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange 32)
  have hsub1 : ∀ z ∈ L1, z ∈ L2 := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hx).2⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hx).2⟩
  have hsub2 : ∀ z ∈ L2, z ∈ L1 := by
    intro z hz
    have hSz : S z = true := (List.mem_filter.mp hz).2
    rcases hcover z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, hSz⟩, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, hSz⟩, rfl⟩)
  have hlen : L1.length = L2.length :=
    Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
  simpa [L1, L2, Le, Lo, List.length_append, List.length_map] using hlen.symm

private theorem exists_true_of_card_pos {n : Nat} {A : Fin n → Bool}
    (hpos : 0 < subsetCard A) : ∃ x : Fin n, A x = true := by
  unfold subsetCard at hpos
  cases h : (List.finRange n).filter A with
  | nil => rw [h] at hpos; simp at hpos
  | cons x _ =>
    have hx : x ∈ (List.finRange n).filter A := by rw [h]; simp
    exact ⟨x, (List.mem_filter.mp hx).2⟩

/-! ### 2. 16-Bit Mask Arithmetic, Balanced Witness BST, and Structural Coset DFS Engine -/

private inductive WitTree where
  | leaf : WitTree
  | node (key val : Nat) (l r : WitTree) : WitTree

private def witLookup : WitTree → Nat → Option Nat
  | .leaf, _ => none
  | .node k v l r, x =>
    if x < k then witLookup l x
    else if k < x then witLookup r x
    else some v

private def mask16Aux (A : Fin 16 → Bool) : (k : Nat) → k ≤ 16 → Nat
  | 0, _ => 0
  | k + 1, hk => mask16Aux A k (by omega) + (A ⟨k, by omega⟩).toNat * 2 ^ k

private def mask16 (A : Fin 16 → Bool) : Nat := mask16Aux A 16 (Nat.le_refl 16)

private theorem mask16Aux_lt (A : Fin 16 → Bool) : ∀ k (hk : k ≤ 16), mask16Aux A k hk < 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [mask16Aux]
  | succ k ih =>
    intro hk
    simp only [mask16Aux, Nat.pow_succ]
    have hprev := ih (by omega)
    cases A ⟨k, by omega⟩ <;> simp <;> omega

private theorem testBit_eq_div_mod (m i : Nat) :
    m.testBit i = ((m / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (m / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem mask16Aux_bit (A : Fin 16 → Bool) :
    ∀ k (hk : k ≤ 16) (i : Fin 16), i.val < k → (mask16Aux A k hk).testBit i.val = A i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    rw [testBit_eq_div_mod]
    unfold mask16Aux
    by_cases hik : i.val < k
    · have hpow : 2 ^ k = 2 ^ i.val * (2 * 2 ^ (k - 1 - i.val)) := by
        have : k = (i.val + 1) + (k - 1 - i.val) := by omega
        conv => lhs; rw [this, Nat.pow_add, Nat.pow_succ]
        ac_rfl
      have hpos : 0 < 2 ^ i.val := Nat.pow_pos (by decide)
      have hmul : (A ⟨k, by omega⟩).toNat * 2 ^ k =
          2 ^ i.val * ((A ⟨k, by omega⟩).toNat * (2 * 2 ^ (k - 1 - i.val))) := by
        rw [hpow]; ac_rfl
      rw [hmul, Nat.add_mul_div_left _ _ hpos]
      have heven : (A ⟨k, by omega⟩).toNat * (2 * 2 ^ (k - 1 - i.val)) =
          2 * ((A ⟨k, by omega⟩).toNat * 2 ^ (k - 1 - i.val)) := by ac_rfl
      rw [heven, Nat.add_mul_mod_self_left, ← testBit_eq_div_mod]
      exact ih (by omega) i hik
    · have heq : i.val = k := by omega
      have hfi : i = ⟨k, by omega⟩ := Fin.ext heq
      rw [heq]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hlt : mask16Aux A k (by omega) < 2 ^ k := mask16Aux_lt A k (by omega)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add, hfi]
      cases A ⟨k, by omega⟩ <;> decide

private theorem mask16_bit (A : Fin 16 → Bool) (i : Fin 16) :
    (mask16 A).testBit i.val = A i :=
  mask16Aux_bit A 16 (Nat.le_refl 16) i i.isLt

/-- Structural recursion on remaining count `rem` so kernel `decide` reduces with zero overhead. -/
private def countAvail (forb : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, pos => (if forb.testBit pos then 0 else 1) + countAvail forb rem (pos + 1)

private theorem countAvail_zero (rem pos : Nat) : countAvail 0 rem pos = rem := by
  induction rem generalizing pos with
  | zero => rfl
  | succ r ih => simp [countAvail, ih]; omega

private theorem countAvail_ge_subset (O : Fin 16 → Bool) (forb : Nat)
    (hforb : ∀ i : Fin 16, forb.testBit i.val = true → O i = false) :
    ∀ rem (p : Nat), p + rem = 16 →
      ((List.finRange 16).filter (fun i => decide (p ≤ i.val) && O i)).length ≤ countAvail forb rem p := by
  intro rem
  induction rem with
  | zero =>
    intro p hp
    have h16 : p = 16 := by omega
    subst h16
    have hemp : (List.finRange 16).filter (fun i : Fin 16 => decide (16 ≤ i.val) && O i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      have : ¬ 16 ≤ i.val := by omega
      simp [this]
    rw [hemp]; simp [countAvail]
  | succ r ih =>
    intro p hp
    have hplt : p < 16 := by omega
    have hsplit : ∀ l : List (Fin 16), l.Nodup →
        (l.filter (fun i => decide (p ≤ i.val) && O i)).length ≤
        (if O ⟨p, hplt⟩ then 1 else 0) +
        (l.filter (fun i => decide (p + 1 ≤ i.val) && O i)).length := by
      intro l hnod
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hnod
        simp only [List.filter_cons]
        by_cases hxp : x.val = p
        · have hx : x = ⟨p, hplt⟩ := Fin.ext hxp
          subst hx
          have h1 : decide (p ≤ p) = true := decide_eq_true (Nat.le_refl p)
          have h2 : decide (p + 1 ≤ p) = false := decide_eq_false (by omega)
          have hxs_eq : xs.filter (fun i => decide (p ≤ i.val) && O i) =
              xs.filter (fun i => decide (p + 1 ≤ i.val) && O i) := by
            apply List.filter_congr
            intro y hy
            have hne : y.val ≠ p := fun hv => by
              have hy_eq : y = ⟨p, hplt⟩ := Fin.ext hv
              exact hnod.1 (hy_eq ▸ hy)
            by_cases hle : p ≤ y.val
            · have hle' : p + 1 ≤ y.val := by omega
              simp [hle, hle']
            · have hle' : ¬ p + 1 ≤ y.val := by omega
              simp [hle, hle']
          rw [hxs_eq]
          simp only [h1, h2, Bool.true_and, Bool.false_and]
          cases O ⟨p, hplt⟩ <;> simp <;> omega
        · have heq : decide (p ≤ x.val) = decide (p + 1 ≤ x.val) := by
            by_cases h : p ≤ x.val
            · have h' : p + 1 ≤ x.val := by omega
              simp [h, h']
            · have h' : ¬ p + 1 ≤ x.val := by omega
              simp [h, h']
          rw [heq]
          have ihv := ihx hnod.2
          cases (decide (p + 1 ≤ x.val) && O x) <;> simp <;> omega
    have h1 := hsplit (List.finRange 16) (List.nodup_finRange 16)
    have h2 := ih (p + 1) (by omega)
    have hfp : (if O ⟨p, hplt⟩ then 1 else 0) ≤ (if forb.testBit p then 0 else 1) := by
      cases hf : forb.testBit p
      · cases O ⟨p, hplt⟩ <;> decide
      · have := hforb ⟨p, hplt⟩ hf
        simp [this]
    unfold countAvail
    omega

private theorem card_prefix_next (A : Fin 16 → Bool) (pos : Nat) (hplt : pos < 16) :
    ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && A i)).length =
    ((List.finRange 16).filter (fun i => decide (i.val < pos) && A i)).length +
    (A ⟨pos, hplt⟩).toNat := by
  have haux : ∀ l : List (Fin 16), l.Nodup →
      (l.filter (fun i => decide (i.val < pos + 1) && A i)).length =
      (l.filter (fun i => decide (i.val < pos) && A i)).length +
      (if ⟨pos, hplt⟩ ∈ l then (A ⟨pos, hplt⟩).toNat else 0) := by
    intro l hnod
    induction l with
    | nil => simp
    | cons x xs ihx =>
      rw [List.nodup_cons] at hnod
      simp only [List.filter_cons, List.mem_cons]
      by_cases hxp : x = ⟨pos, hplt⟩
      · subst hxp
        have hnotmem : ¬ (⟨pos, hplt⟩ ∈ xs) := hnod.1
        have ihv := ihx hnod.2
        simp only [hnotmem, ↓reduceIte, Nat.add_zero] at ihv
        have h1 : decide (pos < pos + 1) = true := decide_eq_true (by omega)
        have h2 : decide (pos < pos) = false := decide_eq_false (by omega)
        simp only [h1, h2, Bool.true_and, Bool.false_and, true_or, ↓reduceIte]
        cases A ⟨pos, hplt⟩ <;> simp [ihv] <;> omega
      · have hne : x.val ≠ pos := fun hv => hxp (Fin.ext hv)
        have heq : decide (x.val < pos + 1) = decide (x.val < pos) := by
          by_cases hlt : x.val < pos
          · have hlt2 : x.val < pos + 1 := by omega
            simp [hlt, hlt2]
          · have hlt2 : ¬ x.val < pos + 1 := by omega
            simp [hlt, hlt2]
        have hneq_sym : ¬ (⟨pos, hplt⟩ = x) := fun h => hxp h.symm
        have ihv := ihx hnod.2
        rw [heq]
        simp only [hneq_sym, false_or]
        cases (decide (x.val < pos) && A x) <;> simp [ihv] <;> omega
  have := haux (List.finRange 16) (List.nodup_finRange 16)
  simpa [List.mem_finRange] using this

private theorem card_split_pos (A : Fin 16 → Bool) (pos : Nat) :
    subsetCard A =
      ((List.finRange 16).filter (fun i => decide (i.val < pos) && A i)).length +
      ((List.finRange 16).filter (fun i => decide (pos ≤ i.val) && A i)).length := by
  unfold subsetCard
  have haux : ∀ l : List (Fin 16),
      (l.filter A).length =
      (l.filter (fun i => decide (i.val < pos) && A i)).length +
      (l.filter (fun i => decide (pos ≤ i.val) && A i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hlt : x.val < pos
      · have hge : ¬ pos ≤ x.val := by omega
        simp only [hlt, hge, decide_true, decide_false, Bool.true_and, Bool.false_and]
        cases A x <;> simp <;> omega
      · have hge : pos ≤ x.val := by omega
        simp only [hlt, hge, decide_false, decide_true, Bool.false_and, Bool.true_and]
        cases A x <;> simp <;> omega
  exact haux (List.finRange 16)

/-- Structurally recursive DFS enumerating all `byMax`-legal subsets of `Fin 16` of size `≥ minSz`. -/
private def dfsAll (byMax : Nat → List (Nat × Nat × Nat)) (minSz : Nat)
    (checkLeaf : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, mask, cnt => if minSz ≤ cnt then checkLeaf cnt mask else true
  | rem + 1, pos, mask, cnt =>
    if cnt + (rem + 1) < minSz then true
    else
      let ok := (byMax pos).all (fun (a, b, c) => !(mask.testBit a && mask.testBit b && mask.testBit c))
      (if ok then dfsAll byMax minSz checkLeaf rem (pos + 1) (mask + 2 ^ pos) (cnt + 1) else true) &&
      dfsAll byMax minSz checkLeaf rem (pos + 1) mask cnt

private theorem dfsAll_from1_sound (byMax : Nat → List (Nat × Nat × Nat)) (minSz : Nat)
    (checkLeaf : Nat → Nat → Bool)
    (A : Fin 16 → Bool) (hA0 : A ⟨0, by decide⟩ = true)
    (hlegal : ∀ p (hp : p < 16), A ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((mask16Aux A p (by omega)).testBit t.1 &&
          (mask16Aux A p (by omega)).testBit t.2.1 &&
          (mask16Aux A p (by omega)).testBit t.2.2) = true)
    (hcard : minSz ≤ subsetCard A)
    (hchk : dfsAll byMax minSz checkLeaf 15 1 1 1 = true) :
    checkLeaf (subsetCard A) (mask16 A) = true := by
  have hmain : ∀ rem (pos : Nat) (hpos : pos ≤ 16), pos + rem = 16 →
      let m := mask16Aux A pos hpos
      let c := ((List.finRange 16).filter (fun i => decide (i.val < pos) && A i)).length
      dfsAll byMax minSz checkLeaf rem pos m c = true →
      checkLeaf (subsetCard A) (mask16 A) = true := by
    intro rem
    induction rem with
    | zero =>
      intro pos hpos hp m c h
      have h16 : pos = 16 := by omega
      subst h16
      have hc : c = subsetCard A := by
        dsimp only [c, subsetCard]
        apply congrArg List.length
        apply List.filter_congr
        intro i _; simp [i.isLt]
      have hm : m = mask16 A := rfl
      unfold dfsAll at h
      rw [hc, hm] at h
      simp only [hcard, ↓reduceIte] at h
      exact h
    | succ r ih =>
      intro pos hpos hp m c h
      have hplt : pos < 16 := by omega
      unfold dfsAll at h
      have hrem_bound : subsetCard A ≤ c + (r + 1) := by
        have hsp := card_split_pos A pos
        have htail := countAvail_ge_subset A 0 (by intro i hi; simp at hi) (r + 1) pos hp
        rw [countAvail_zero] at htail
        dsimp only [c]; omega
      have hnot_prune : ¬ (c + (r + 1) < minSz) := by omega
      simp only [hnot_prune, ↓reduceIte, Bool.and_eq_true] at h
      have hc_next := card_prefix_next A pos hplt
      have hm_next : mask16Aux A (pos + 1) (by omega) = m + (A ⟨pos, hplt⟩).toNat * 2 ^ pos := rfl
      cases hAp : A ⟨pos, hplt⟩
      · have hm0 : mask16Aux A (pos + 1) (by omega) = m := by rw [hm_next, hAp]; simp
        have hc0 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && A i)).length = c := by
          rw [hc_next, hAp]; simp [c]
        have hrec := ih (pos + 1) (by omega) (by omega)
        rw [hm0, hc0] at hrec
        exact hrec h.2
      · have hok : (byMax pos).all (fun (a, b, c) => !(m.testBit a && m.testBit b && m.testBit c)) = true := by
          rw [List.all_eq_true]
          exact hlegal pos hplt hAp
        have h1 := h.1
        simp only [hok, ↓reduceIte] at h1
        have hm1 : mask16Aux A (pos + 1) (by omega) = m + 2 ^ pos := by rw [hm_next, hAp]; simp
        have hc1 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && A i)).length = c + 1 := by
          rw [hc_next, hAp]; simp [c]
        have hrec := ih (pos + 1) (by omega) (by omega)
        rw [hm1, hc1] at hrec
        exact hrec h1
  have hm1 : mask16Aux A 1 (by decide) = 1 := by
    change mask16Aux A 0 (by decide) + (A ⟨0, by decide⟩).toNat * 2 ^ 0 = 1
    rw [hA0]; rfl
  have hc1 : ((List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 1) && A i)).length = 1 := by
    have h0 := card_prefix_next A 0 (by decide)
    have hemp : (List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && A i) = [] := by
      rw [List.filter_eq_nil_iff]; intro i _; simp
    rw [hemp, hA0] at h0
    exact h0
  have h1 := hmain 15 1 (by decide) rfl
  rw [hm1, hc1] at h1
  exact h1 hchk

/-- Structurally recursive DFS refuting any `byMax`-legal + `adj`-independent subset `O ⊆ Fin 16`
    of cardinality `≥ needO`. -/
private def dfsNoO (byMax : Nat → List (Nat × Nat × Nat)) (adj : List Nat) (needO : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, cnt => decide (cnt < needO)
  | rem + 1, pos, mask, forb, cnt =>
    if needO ≤ cnt then false
    else if cnt + countAvail forb (rem + 1) pos < needO then true
    else
      let pickOk :=
        if forb.testBit pos then true
        else
          let ok := (byMax pos).all (fun (a, b, c) => !(mask.testBit a && mask.testBit b && mask.testBit c))
          if ok then dfsNoO byMax adj needO rem (pos + 1) (mask + 2 ^ pos) (forb ||| adj.getD pos 0) (cnt + 1)
          else true
      pickOk && dfsNoO byMax adj needO rem (pos + 1) mask forb cnt

private theorem dfsNoO_sound (byMax : Nat → List (Nat × Nat × Nat)) (adj : List Nat) (needO : Nat)
    (O : Fin 16 → Bool)
    (hlegal : ∀ p (hp : p < 16), O ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((mask16Aux O p (by omega)).testBit t.1 &&
          (mask16Aux O p (by omega)).testBit t.2.1 &&
          (mask16Aux O p (by omega)).testBit t.2.2) = true)
    (hadj : ∀ (p : Nat) (hp : p < 16) (q : Fin 16),
      O ⟨p, hp⟩ = true → (adj.getD p 0).testBit q.val = true → O q = false)
    (hcard : needO ≤ subsetCard O)
    (hchk : dfsNoO byMax adj needO 16 0 0 0 0 = true) : False := by
  have hmain : ∀ rem (pos : Nat) (hpos : pos ≤ 16), pos + rem = 16 →
      ∀ (forb : Nat),
      (∀ q : Fin 16, forb.testBit q.val = true → O q = false) →
      let m := mask16Aux O pos hpos
      let c := ((List.finRange 16).filter (fun i => decide (i.val < pos) && O i)).length
      dfsNoO byMax adj needO rem pos m forb c = true → False := by
    intro rem
    induction rem with
    | zero =>
      intro pos hpos hp forb _ m c h
      have h16 : pos = 16 := by omega
      subst h16
      have hc : c = subsetCard O := by
        dsimp only [c, subsetCard]
        apply congrArg List.length
        apply List.filter_congr
        intro i _; simp [i.isLt]
      unfold dfsNoO at h
      rw [hc] at h
      have hlt : subsetCard O < needO := of_decide_eq_true h
      omega
    | succ r ih =>
      intro pos hpos hp forb hforb m c h
      have hplt : pos < 16 := by omega
      unfold dfsNoO at h
      by_cases hge : needO ≤ c
      · simp [hge] at h
      · simp only [hge, ↓reduceIte] at h
        have hrem_bound : subsetCard O ≤ c + countAvail forb (r + 1) pos := by
          have hsp := card_split_pos O pos
          have hca := countAvail_ge_subset O forb hforb (r + 1) pos hp
          dsimp only [c]; omega
        have hnot_prune : ¬ (c + countAvail forb (r + 1) pos < needO) := by omega
        simp only [hnot_prune, ↓reduceIte, Bool.and_eq_true] at h
        have hc_next := card_prefix_next O pos hplt
        have hm_next : mask16Aux O (pos + 1) (by omega) = m + (O ⟨pos, hplt⟩).toNat * 2 ^ pos := rfl
        cases hOp : O ⟨pos, hplt⟩
        · have hm0 : mask16Aux O (pos + 1) (by omega) = m := by rw [hm_next, hOp]; simp
          have hc0 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && O i)).length = c := by
            rw [hc_next, hOp]; simp [c]
          have hrec := ih (pos + 1) (by omega) (by omega) forb hforb
          rw [hm0, hc0] at hrec
          exact hrec h.2
        · have hnotforb : forb.testBit pos = false := by
            cases hf : forb.testBit pos
            · rfl
            · have := hforb ⟨pos, hplt⟩ hf
              rw [hOp] at this; cases this
          have hok : (byMax pos).all (fun (a, b, c) => !(m.testBit a && m.testBit b && m.testBit c)) = true := by
            rw [List.all_eq_true]
            exact hlegal pos hplt hOp
          have h1 := h.1
          simp only [hnotforb, ↓reduceIte, hok] at h1
          have hm1 : mask16Aux O (pos + 1) (by omega) = m + 2 ^ pos := by rw [hm_next, hOp]; simp
          have hc1 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && O i)).length = c + 1 := by
            rw [hc_next, hOp]; simp [c]
          have hforb' : ∀ q : Fin 16, (forb ||| adj.getD pos 0).testBit q.val = true → O q = false := by
            intro q hq
            rw [Nat.testBit_or, Bool.or_eq_true] at hq
            rcases hq with hq | hq
            · exact hforb q hq
            · exact hadj pos hplt q hOp hq
          have hrec := ih (pos + 1) (by omega) (by omega) (forb ||| adj.getD pos 0) hforb'
          rw [hm1, hc1] at hrec
          exact hrec h1
  have hc0 : ((List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && O i)).length = 0 := by
    have : (List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && O i) = [] := by
      rw [List.filter_eq_nil_iff]; intro i _; simp
    rw [this]; rfl
  have h0 := hmain 16 0 (by decide) rfl 0 (by intro q hq; simp at hq)
  rw [hc0] at h0
  exact h0 hchk

private def checkByMaxValid (G : FinGroup 16) (byMax : Nat → List (Nat × Nat × Nat)) : Bool :=
  (List.finRange 16).all fun p =>
    (byMax p.val).all fun (a, b, c) =>
      decide (a < p.val) && decide (b < p.val) && decide (c < p.val) &&
      (List.finRange 16).any fun start =>
        (List.finRange 16).any fun step =>
          let t0 := start
          let t1 := G.mul start step
          let t2 := G.mul t1 step
          let t3 := G.mul t2 step
          (t0 != t1) && (t0 != t2) && (t0 != t3) &&
          (t1 != t2) && (t1 != t3) && (t2 != t3) &&
          [a, b, c, p.val].all (fun v => v == t0.val || v == t1.val || v == t2.val || v == t3.val) &&
          [t0.val, t1.val, t2.val, t3.val].all (fun v => v == a || v == b || v == c || v == p.val)

private theorem byMax_legal_of_ap4Free (G : FinGroup 16) (byMax : Nat → List (Nat × Nat × Nat))
    (hvalid : checkByMaxValid G byMax = true)
    (A : Fin 16 → Bool) (hfree : G.AP4Free A) :
    ∀ p (hp : p < 16), A ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((mask16Aux A p (by omega)).testBit t.1 &&
          (mask16Aux A p (by omega)).testBit t.2.1 &&
          (mask16Aux A p (by omega)).testBit t.2.2) = true := by
  intro p hp hAp ⟨a, b, c⟩ hmem
  unfold checkByMaxValid at hvalid
  have hpv := List.all_eq_true.mp hvalid ⟨p, hp⟩ (List.mem_finRange _)
  have htv := List.all_eq_true.mp hpv (a, b, c) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htv
  obtain ⟨⟨⟨hap, hbp⟩, hcp⟩, hany⟩ := htv
  have ha16 : a < 16 := by omega
  have hb16 : b < 16 := by omega
  have hc16 : c < 16 := by omega
  rw [mask16Aux_bit A p (by omega) ⟨a, ha16⟩ hap,
      mask16Aux_bit A p (by omega) ⟨b, hb16⟩ hbp,
      mask16Aux_bit A p (by omega) ⟨c, hc16⟩ hcp]
  cases hAa : A ⟨a, ha16⟩ <;> cases hAb : A ⟨b, hb16⟩ <;> cases hAc : A ⟨c, hc16⟩
  all_goals try rfl
  exfalso
  obtain ⟨start, _, hany2⟩ := List.any_eq_true.mp hany
  obtain ⟨step, _, hmatch⟩ := List.any_eq_true.mp hany2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩, _⟩, hsub⟩ := hmatch
  have hmemA : ∀ t : Fin 16, (t.val == a || t.val == b || t.val == c || t.val == p) = true → A t = true := by
    intro t ht
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with ((h | h) | h) | h
    · have : t = ⟨a, ha16⟩ := Fin.ext h; rw [this]; exact hAa
    · have : t = ⟨b, hb16⟩ := Fin.ext h; rw [this]; exact hAb
    · have : t = ⟨c, hc16⟩ := Fin.ext h; rw [this]; exact hAc
    · have : t = ⟨p, hp⟩ := Fin.ext h; rw [this]; exact hAp
  have hall := List.all_eq_true.mp hsub
  exact hfree ⟨start, step,
    hmemA _ (hall _ (by simp)),
    hmemA _ (hall _ (by simp)),
    hmemA _ (hall _ (by simp)),
    hmemA _ (hall _ (by simp)),
    d01, d02, d03, d12, d13, d23⟩

/-! ### 3. Exact Upper Bound `alpha4(Z_32) ≤ 13` → `Z_2 × Z_32 = 26`, `Z_64 ≤ 26` -/

private def byMax16 : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [(0, 1, 2)]
  | 4 => [(1, 2, 3)]
  | 5 => [(2, 3, 4)]
  | 6 => [(0, 2, 4), (3, 4, 5)]
  | 7 => [(1, 3, 5), (4, 5, 6)]
  | 8 => [(2, 4, 6), (5, 6, 7)]
  | 9 => [(0, 3, 6), (0, 2, 7), (3, 5, 7), (6, 7, 8)]
  | 10 => [(1, 4, 7), (1, 3, 8), (4, 6, 8), (0, 4, 6), (7, 8, 9)]
  | 11 => [(0, 2, 9), (0, 1, 6), (2, 5, 8), (2, 4, 9), (5, 7, 9), (1, 5, 7), (0, 5, 6), (8, 9, 10), (0, 5, 10)]
  | 12 => [(0, 4, 8), (0, 2, 6), (1, 3, 10), (1, 2, 7), (3, 6, 9), (3, 5, 10), (6, 8, 10), (2, 6, 8), (1, 6, 7), (9, 10, 11), (0, 6, 10), (1, 6, 11)]
  | 13 => [(0, 7, 10), (1, 5, 9), (1, 3, 7), (2, 4, 11), (2, 3, 8), (0, 3, 10), (4, 7, 10), (4, 6, 11), (0, 3, 6), (7, 9, 11), (3, 7, 9), (2, 7, 8), (10, 11, 12), (1, 7, 11), (2, 7, 12)]
  | 14 => [(0, 5, 7), (0, 4, 10), (0, 10, 12), (1, 8, 11), (2, 6, 10), (2, 4, 8), (0, 2, 12), (3, 5, 12), (3, 4, 9), (1, 4, 11), (0, 2, 4), (5, 8, 11), (5, 7, 12), (1, 4, 7), (8, 10, 12), (4, 8, 10), (3, 8, 9), (0, 7, 9), (11, 12, 13), (2, 8, 12), (3, 8, 13)]
  | 15 => [(0, 5, 10), (0, 13, 14), (1, 6, 8), (1, 5, 11), (1, 11, 13), (0, 1, 14), (2, 9, 12), (0, 1, 2), (3, 7, 11), (3, 5, 9), (1, 3, 13), (4, 6, 13), (4, 5, 10), (2, 5, 12), (1, 3, 5), (6, 9, 12), (6, 8, 13), (2, 5, 8), (9, 11, 13), (5, 9, 11), (4, 9, 10), (1, 8, 10), (12, 13, 14), (3, 9, 13), (4, 9, 14)]
  | _ => []

private theorem byMax16_valid : checkByMaxValid Z16 byMax16 = true := by decide

private def orbits16 : List (Nat × Nat) :=
  [(7, 439), (7, 823), (7, 827), (7, 871), (7, 1261), (7, 1335), (7, 1389), (7, 1437), (7, 1447), (7, 1453), (7, 1591), (7, 1639), (7, 1815), (7, 1831), (7, 2461), (7, 2843), (7, 2859), (8, 1847), (8, 2875)]

private def witTree16_0 : WitTree := (.node 1831 (1 * 16 + 0) (.node 1437 (1 * 16 + 0) (.node 923 (15 * 16 + 9) (.node 827 (1 * 16 + 0) (.node 475 (15 * 16 + 8) (.node 439 (1 * 16 + 0) .leaf .leaf) (.node 823 (1 * 16 + 0) .leaf .leaf)) (.node 883 (15 * 16 + 9) (.node 871 (1 * 16 + 0) .leaf .leaf) .leaf)) (.node 1335 (1 * 16 + 0) (.node 1255 (11 * 16 + 10) (.node 947 (15 * 16 + 9) .leaf .leaf) (.node 1261 (1 * 16 + 0) .leaf .leaf)) (.node 1389 (1 * 16 + 0) (.node 1383 (11 * 16 + 10) .leaf .leaf) .leaf))) (.node 1591 (1 * 16 + 0) (.node 1465 (15 * 16 + 10) (.node 1453 (1 * 16 + 0) (.node 1447 (1 * 16 + 0) .leaf .leaf) (.node 1461 (15 * 16 + 10) .leaf .leaf)) (.node 1485 (15 * 16 + 10) (.node 1479 (5 * 16 + 8) .leaf .leaf) .leaf)) (.node 1763 (5 * 16 + 7) (.node 1639 (1 * 16 + 0) (.node 1595 (11 * 16 + 3) .leaf .leaf) .leaf) (.node 1821 (11 * 16 + 2) (.node 1815 (1 * 16 + 0) .leaf .leaf) .leaf)))) (.node 2489 (3 * 16 + 5) (.node 1891 (15 * 16 + 10) (.node 1847 (1 * 16 + 0) (.node 1843 (15 * 16 + 10) (.node 1837 (5 * 16 + 0) .leaf .leaf) (.node 1845 (5 * 16 + 0) .leaf .leaf)) (.node 1863 (7 * 16 + 10) (.node 1849 (5 * 16 + 0) .leaf .leaf) .leaf)) (.node 2455 (3 * 16 + 2) (.node 1895 (15 * 16 + 10) (.node 1893 (15 * 16 + 10) .leaf .leaf) (.node 2363 (3 * 16 + 5) .leaf .leaf)) (.node 2461 (1 * 16 + 0) (.node 2459 (3 * 16 + 8) .leaf .leaf) .leaf))) (.node 2867 (5 * 16 + 1) (.node 2715 (3 * 16 + 11) (.node 2521 (13 * 16 + 6) (.node 2509 (11 * 16 + 0) .leaf .leaf) (.node 2619 (5 * 16 + 1) .leaf .leaf)) (.node 2859 (1 * 16 + 0) (.node 2843 (1 * 16 + 0) .leaf .leaf) .leaf)) (.node 2955 (3 * 16 + 8) (.node 2875 (1 * 16 + 0) (.node 2873 (5 * 16 + 11) .leaf .leaf) .leaf) (.node 2969 (15 * 16 + 11) (.node 2963 (9 * 16 + 7) .leaf .leaf) .leaf)))))
private def witTree16_1 : WitTree := (.node 4963 (3 * 16 + 0) (.node 3611 (3 * 16 + 11) (.node 3469 (5 * 16 + 3) (.node 3357 (5 * 16 + 11) (.node 3277 (11 * 16 + 10) (.node 3229 (7 * 16 + 4) .leaf .leaf) (.node 3351 (3 * 16 + 2) .leaf .leaf)) (.node 3463 (3 * 16 + 2) (.node 3405 (7 * 16 + 3) .leaf .leaf) .leaf)) (.node 3525 (11 * 16 + 10) (.node 3481 (13 * 16 + 3) (.node 3477 (13 * 16 + 0) .leaf .leaf) (.node 3485 (13 * 16 + 3) .leaf .leaf)) (.node 3533 (15 * 16 + 11) (.node 3529 (13 * 16 + 6) .leaf .leaf) .leaf))) (.node 4723 (5 * 16 + 12) (.node 4525 (7 * 16 + 2) (.node 3737 (13 * 16 + 9) (.node 3723 (13 * 16 + 9) .leaf .leaf) (.node 4459 (9 * 16 + 6) .leaf .leaf)) (.node 4667 (9 * 16 + 1) (.node 4663 (7 * 16 + 4) .leaf .leaf) .leaf)) (.node 4903 (7 * 16 + 2) (.node 4787 (5 * 16 + 7) (.node 4763 (3 * 16 + 1) .leaf .leaf) .leaf) (.node 4909 (13 * 16 + 8) (.node 4907 (9 * 16 + 8) .leaf .leaf) .leaf)))) (.node 5685 (7 * 16 + 4) (.node 5517 (9 * 16 + 8) (.node 5277 (3 * 16 + 4) (.node 5027 (7 * 16 + 9) (.node 5003 (7 * 16 + 9) .leaf .leaf) (.node 5175 (11 * 16 + 4) .leaf .leaf)) (.node 5415 (9 * 16 + 8) (.node 5301 (9 * 16 + 10) .leaf .leaf) .leaf)) (.node 5661 (13 * 16 + 2) (.node 5541 (7 * 16 + 2) (.node 5539 (9 * 16 + 8) .leaf .leaf) (.node 5655 (3 * 16 + 1) .leaf .leaf)) (.node 5683 (11 * 16 + 9) (.node 5671 (7 * 16 + 2) .leaf .leaf) .leaf))) (.node 5923 (9 * 16 + 8) (.node 5809 (9 * 16 + 10) (.node 5785 (3 * 16 + 4) (.node 5687 (11 * 16 + 9) .leaf .leaf) (.node 5795 (7 * 16 + 9) .leaf .leaf)) (.node 5901 (3 * 16 + 10) (.node 5895 (1 * 16 + 8) .leaf .leaf) .leaf)) (.node 6199 (5 * 16 + 2) (.node 5927 (9 * 16 + 8) (.node 5925 (13 * 16 + 8) .leaf .leaf) .leaf) (.node 6299 (3 * 16 + 11) (.node 6203 (15 * 16 + 5) .leaf .leaf) .leaf)))))
private def witTree16_2 : WitTree := (.node 2971 (3 * 16 + 8) witTree16_0 witTree16_1)
private def witTree16_3 : WitTree := (.node 7191 (5 * 16 + 2) (.node 6715 (5 * 16 + 12) (.node 6541 (5 * 16 + 3) (.node 6361 (13 * 16 + 12) (.node 6325 (7 * 16 + 4) (.node 6317 (9 * 16 + 3) .leaf .leaf) (.node 6329 (9 * 16 + 3) .leaf .leaf)) (.node 6539 (11 * 16 + 0) (.node 6443 (11 * 16 + 5) .leaf .leaf) .leaf)) (.node 6699 (9 * 16 + 1) (.node 6601 (11 * 16 + 0) (.node 6569 (11 * 16 + 5) .leaf .leaf) (.node 6683 (5 * 16 + 12) .leaf .leaf)) (.node 6713 (9 * 16 + 3) (.node 6707 (5 * 16 + 12) .leaf .leaf) .leaf))) (.node 6947 (13 * 16 + 1) (.node 6811 (7 * 16 + 4) (.node 6803 (5 * 16 + 7) (.node 6795 (7 * 16 + 11) .leaf .leaf) (.node 6809 (7 * 16 + 4) .leaf .leaf)) (.node 6923 (1 * 16 + 8) (.node 6865 (7 * 16 + 6) .leaf .leaf) .leaf)) (.node 7043 (1 * 16 + 7) (.node 6955 (9 * 16 + 8) (.node 6953 (13 * 16 + 11) .leaf .leaf) .leaf) (.node 7051 (11 * 16 + 0) (.node 7049 (7 * 16 + 11) .leaf .leaf) .leaf)))) (.node 8503 (3 * 16 + 2) (.node 7437 (5 * 16 + 3) (.node 7321 (9 * 16 + 10) (.node 7309 (9 * 16 + 10) (.node 7197 (7 * 16 + 4) .leaf .leaf) (.node 7317 (7 * 16 + 4) .leaf .leaf)) (.node 7431 (11 * 16 + 10) (.node 7325 (7 * 16 + 4) .leaf .leaf) .leaf)) (.node 7565 (5 * 16 + 3) (.node 7557 (5 * 16 + 8) (.node 7555 (11 * 16 + 10) .leaf .leaf) (.node 7561 (9 * 16 + 8) .leaf .leaf)) (.node 8423 (5 * 16 + 13) (.node 8375 (15 * 16 + 7) .leaf .leaf) .leaf))) (.node 8915 (3 * 16 + 1) (.node 8627 (13 * 16 + 0) (.node 8551 (5 * 16 + 8) (.node 8507 (13 * 16 + 3) .leaf .leaf) (.node 8563 (15 * 16 + 8) .leaf .leaf)) (.node 8659 (13 * 16 + 6) (.node 8633 (13 * 16 + 3) .leaf .leaf) .leaf)) (.node 9013 (11 * 16 + 2) (.node 8987 (13 * 16 + 9) (.node 8983 (9 * 16 + 0) .leaf .leaf) .leaf) (.node 9031 (9 * 16 + 0) (.node 9017 (11 * 16 + 13) .leaf .leaf) .leaf)))))
private def witTree16_4 : WitTree := (.node 10051 (7 * 16 + 10) (.node 9573 (3 * 16 + 10) (.node 9495 (13 * 16 + 0) (.node 9137 (9 * 16 + 5) (.node 9073 (7 * 16 + 8) (.node 9061 (13 * 16 + 8) .leaf .leaf) (.node 9107 (9 * 16 + 7) .leaf .leaf)) (.node 9319 (11 * 16 + 10) (.node 9271 (13 * 16 + 0) .leaf .leaf) .leaf)) (.node 9527 (13 * 16 + 0) (.node 9523 (13 * 16 + 0) (.node 9511 (3 * 16 + 2) .leaf .leaf) (.node 9525 (5 * 16 + 0) .leaf .leaf)) (.node 9571 (11 * 16 + 10) (.node 9543 (7 * 16 + 10) .leaf .leaf) .leaf))) (.node 10003 (7 * 16 + 10) (.node 9799 (9 * 16 + 0) (.node 9751 (9 * 16 + 0) (.node 9575 (11 * 16 + 10) .leaf .leaf) (.node 9781 (5 * 16 + 0) .leaf .leaf)) (.node 9991 (1 * 16 + 8) (.node 9829 (3 * 16 + 10) .leaf .leaf) .leaf)) (.node 10021 (3 * 16 + 10) (.node 10007 (9 * 16 + 0) (.node 10005 (9 * 16 + 0) .leaf .leaf) .leaf) (.node 10037 (5 * 16 + 0) (.node 10033 (5 * 16 + 0) .leaf .leaf) .leaf)))) (.node 10649 (13 * 16 + 3) (.node 10425 (13 * 16 + 3) (.node 10085 (3 * 16 + 10) (.node 10055 (7 * 16 + 10) (.node 10053 (3 * 16 + 10) .leaf .leaf) (.node 10081 (3 * 16 + 10) .leaf .leaf)) (.node 10413 (7 * 16 + 13) (.node 10299 (15 * 16 + 5) .leaf .leaf) .leaf)) (.node 10547 (3 * 16 + 5) (.node 10539 (3 * 16 + 5) (.node 10523 (13 * 16 + 3) .leaf .leaf) .leaf) (.node 10555 (3 * 16 + 5) (.node 10553 (3 * 16 + 5) .leaf .leaf) .leaf))) (.node 11027 (9 * 16 + 0) (.node 10779 (13 * 16 + 9) (.node 10673 (3 * 16 + 5) (.node 10665 (5 * 16 + 3) .leaf .leaf) (.node 10681 (13 * 16 + 3) .leaf .leaf)) (.node 11019 (1 * 16 + 8) (.node 10809 (7 * 16 + 13) .leaf .leaf) .leaf)) (.node 11049 (3 * 16 + 13) (.node 11035 (9 * 16 + 0) (.node 11033 (11 * 16 + 13) .leaf .leaf) .leaf) (.node 11065 (11 * 16 + 13) (.node 11057 (5 * 16 + 11) .leaf .leaf) .leaf)))))
private def witTree16_5 : WitTree := (.node 9043 (7 * 16 + 1) witTree16_3 witTree16_4)
private def witTree16_6 : WitTree := (.node 6301 (7 * 16 + 4) witTree16_2 witTree16_5)
private def witTree16_7 : WitTree := (.node 13067 (5 * 16 + 9) (.node 12823 (15 * 16 + 4) (.node 12467 (5 * 16 + 13) (.node 12343 (15 * 16 + 5) (.node 11589 (9 * 16 + 0) (.node 11539 (13 * 16 + 0) .leaf .leaf) (.node 11795 (3 * 16 + 11) .leaf .leaf)) (.node 12403 (15 * 16 + 6) (.node 12347 (15 * 16 + 5) .leaf .leaf) .leaf)) (.node 12643 (11 * 16 + 5) (.node 12583 (5 * 16 + 8) (.node 12473 (9 * 16 + 3) .leaf .leaf) (.node 12587 (5 * 16 + 3) .leaf .leaf)) (.node 12713 (5 * 16 + 3) (.node 12707 (5 * 16 + 8) .leaf .leaf) .leaf))) (.node 12913 (7 * 16 + 6) (.node 12853 (7 * 16 + 13) (.node 12829 (13 * 16 + 2) (.node 12827 (13 * 16 + 12) .leaf .leaf) (.node 12845 (3 * 16 + 13) .leaf .leaf)) (.node 12883 (13 * 16 + 12) (.node 12857 (9 * 16 + 3) .leaf .leaf) .leaf)) (.node 13009 (13 * 16 + 12) (.node 12977 (9 * 16 + 12) (.node 12947 (3 * 16 + 1) .leaf .leaf) .leaf) (.node 13063 (15 * 16 + 2) (.node 13025 (3 * 16 + 7) .leaf .leaf) .leaf)))) (.node 13605 (5 * 16 + 8) (.node 13335 (15 * 16 + 4) (.node 13153 (3 * 16 + 13) (.node 13097 (3 * 16 + 13) (.node 13093 (13 * 16 + 8) .leaf .leaf) (.node 13123 (11 * 16 + 0) .leaf .leaf)) (.node 13217 (1 * 16 + 5) (.node 13187 (1 * 16 + 7) .leaf .leaf) .leaf)) (.node 13367 (15 * 16 + 5) (.node 13363 (11 * 16 + 4) (.node 13351 (11 * 16 + 10) .leaf .leaf) (.node 13365 (7 * 16 + 13) .leaf .leaf)) (.node 13603 (11 * 16 + 10) (.node 13575 (5 * 16 + 8) .leaf .leaf) .leaf))) (.node 13873 (3 * 16 + 4) (.node 13845 (3 * 16 + 4) (.node 13831 (15 * 16 + 2) (.node 13607 (5 * 16 + 8) .leaf .leaf) (.node 13843 (3 * 16 + 1) .leaf .leaf)) (.node 13861 (3 * 16 + 10) (.node 13847 (3 * 16 + 1) .leaf .leaf) .leaf)) (.node 14085 (1 * 16 + 8) (.node 14083 (1 * 16 + 8) (.node 13877 (7 * 16 + 13) .leaf .leaf) .leaf) (.node 14113 (3 * 16 + 10) (.node 14087 (1 * 16 + 8) .leaf .leaf) .leaf)))))
private def witTree16_8 : WitTree := (.node 14905 (7 * 16 + 13) (.node 14627 (11 * 16 + 5) (.node 14395 (15 * 16 + 5) (.node 14381 (1 * 16 + 11) (.node 14375 (11 * 16 + 5) (.node 14363 (1 * 16 + 11) .leaf .leaf) (.node 14379 (11 * 16 + 5) .leaf .leaf)) (.node 14393 (1 * 16 + 11) (.node 14387 (1 * 16 + 11) .leaf .leaf) .leaf)) (.node 14521 (9 * 16 + 3) (.node 14505 (9 * 16 + 3) (.node 14489 (7 * 16 + 13) .leaf .leaf) (.node 14513 (7 * 16 + 13) .leaf .leaf)) (.node 14603 (5 * 16 + 3) (.node 14599 (5 * 16 + 8) .leaf .leaf) .leaf))) (.node 14859 (1 * 16 + 9) (.node 14753 (11 * 16 + 5) (.node 14635 (11 * 16 + 5) (.node 14633 (3 * 16 + 13) .leaf .leaf) (.node 14729 (5 * 16 + 3) .leaf .leaf)) (.node 14785 (11 * 16 + 0) (.node 14761 (5 * 16 + 3) .leaf .leaf) .leaf)) (.node 14875 (13 * 16 + 12) (.node 14873 (7 * 16 + 13) (.node 14867 (1 * 16 + 9) .leaf .leaf) .leaf) (.node 14897 (7 * 16 + 13) (.node 14889 (3 * 16 + 13) .leaf .leaf) .leaf)))) (.node 16839 (11 * 16 + 0) (.node 16699 (1 * 16 + 14) (.node 15137 (13 * 16 + 11) (.node 15113 (3 * 16 + 13) (.node 15107 (1 * 16 + 8) .leaf .leaf) (.node 15115 (1 * 16 + 8) .leaf .leaf)) (.node 15169 (1 * 16 + 6) (.node 15145 (3 * 16 + 13) .leaf .leaf) .leaf)) (.node 16747 (1 * 16 + 14) (.node 16743 (1 * 16 + 14) (.node 16731 (1 * 16 + 14) .leaf .leaf) .leaf) (.node 16755 (15 * 16 + 8) (.node 16749 (15 * 16 + 8) .leaf .leaf) .leaf))) (.node 17203 (11 * 16 + 8) (.node 16999 (1 * 16 + 14) (.node 16845 (5 * 16 + 14) (.node 16843 (5 * 16 + 14) .leaf .leaf) (.node 16857 (15 * 16 + 8) .leaf .leaf)) (.node 17191 (7 * 16 + 2) (.node 17011 (11 * 16 + 14) .leaf .leaf) .leaf)) (.node 17251 (5 * 16 + 1) (.node 17235 (7 * 16 + 1) (.node 17223 (5 * 16 + 9) .leaf .leaf) .leaf) (.node 17255 (13 * 16 + 1) (.node 17253 (13 * 16 + 14) .leaf .leaf) .leaf)))))
private def witTree16_9 : WitTree := (.node 14117 (13 * 16 + 8) witTree16_7 witTree16_8)
private def witTree16_10 : WitTree := (.node 18829 (5 * 16 + 14) (.node 17965 (7 * 16 + 2) (.node 17769 (7 * 16 + 0) (.node 17703 (3 * 16 + 2) (.node 17515 (7 * 16 + 0) (.node 17267 (15 * 16 + 9) .leaf .leaf) (.node 17611 (13 * 16 + 6) .leaf .leaf)) (.node 17763 (9 * 16 + 6) (.node 17709 (9 * 16 + 8) .leaf .leaf) .leaf)) (.node 17865 (13 * 16 + 6) (.node 17805 (7 * 16 + 2) (.node 17799 (13 * 16 + 0) .leaf .leaf) (.node 17859 (3 * 16 + 8) .leaf .leaf)) (.node 17963 (9 * 16 + 1) (.node 17959 (7 * 16 + 2) .leaf .leaf) .leaf))) (.node 18273 (5 * 16 + 6) (.node 18213 (7 * 16 + 2) (.node 18183 (7 * 16 + 2) (.node 18019 (5 * 16 + 1) .leaf .leaf) (.node 18211 (9 * 16 + 8) .leaf .leaf)) (.node 18243 (5 * 16 + 1) (.node 18215 (7 * 16 + 2) .leaf .leaf) .leaf)) (.node 18649 (13 * 16 + 6) (.node 18637 (11 * 16 + 0) (.node 18275 (5 * 16 + 1) .leaf .leaf) .leaf) (.node 18777 (3 * 16 + 8) (.node 18765 (5 * 16 + 14) .leaf .leaf) .leaf)))) (.node 19785 (5 * 16 + 6) (.node 18987 (7 * 16 + 11) (.node 18893 (5 * 16 + 14) (.node 18885 (9 * 16 + 14) (.node 18841 (3 * 16 + 8) .leaf .leaf) (.node 18889 (3 * 16 + 8) .leaf .leaf)) (.node 18905 (3 * 16 + 8) (.node 18897 (3 * 16 + 8) .leaf .leaf) .leaf)) (.node 19597 (7 * 16 + 11) (.node 19591 (13 * 16 + 0) (.node 19281 (9 * 16 + 14) .leaf .leaf) (.node 19595 (3 * 16 + 11) .leaf .leaf)) (.node 19725 (7 * 16 + 11) (.node 19657 (13 * 16 + 6) .leaf .leaf) .leaf))) (.node 20571 (15 * 16 + 6) (.node 19905 (1 * 16 + 6) (.node 19849 (3 * 16 + 8) (.node 19845 (3 * 16 + 2) .leaf .leaf) (.node 19853 (7 * 16 + 11) .leaf .leaf)) (.node 19979 (1 * 16 + 9) (.node 19913 (13 * 16 + 6) .leaf .leaf) .leaf)) (.node 20811 (9 * 16 + 6) (.node 20697 (13 * 16 + 12) (.node 20595 (5 * 16 + 12) .leaf .leaf) .leaf) (.node 20875 (7 * 16 + 0) (.node 20835 (7 * 16 + 0) .leaf .leaf) .leaf)))))
private def witTree16_11 : WitTree := (.node 24691 (15 * 16 + 6) (.node 22737 (9 * 16 + 12) (.node 21315 (7 * 16 + 9) (.node 21105 (9 * 16 + 12) (.node 21075 (5 * 16 + 12) (.node 21043 (11 * 16 + 14) .leaf .leaf) (.node 21091 (5 * 16 + 12) .leaf .leaf)) (.node 21283 (7 * 16 + 9) (.node 21107 (5 * 16 + 12) .leaf .leaf) .leaf)) (.node 22667 (9 * 16 + 1) (.node 21347 (7 * 16 + 9) (.node 21345 (3 * 16 + 0) .leaf .leaf) (.node 22617 (1 * 16 + 11) .leaf .leaf)) (.node 22729 (11 * 16 + 0) (.node 22681 (9 * 16 + 3) .leaf .leaf) .leaf))) (.node 23075 (7 * 16 + 11) (.node 22977 (11 * 16 + 0) (.node 22857 (3 * 16 + 0) (.node 22745 (9 * 16 + 3) .leaf .leaf) (.node 22921 (5 * 16 + 14) .leaf .leaf)) (.node 23051 (1 * 16 + 9) (.node 22985 (11 * 16 + 0) .leaf .leaf) .leaf)) (.node 23361 (1 * 16 + 6) (.node 23121 (7 * 16 + 6) (.node 23089 (9 * 16 + 12) .leaf .leaf) .leaf) (.node 24679 (1 * 16 + 13) (.node 24635 (15 * 16 + 5) .leaf .leaf) .leaf)))) (.node 25133 (9 * 16 + 3) (.node 24933 (1 * 16 + 13) (.node 24903 (5 * 16 + 14) (.node 24871 (3 * 16 + 2) (.node 24775 (11 * 16 + 0) .leaf .leaf) (.node 24883 (3 * 16 + 5) .leaf .leaf)) (.node 24931 (1 * 16 + 13) (.node 24915 (3 * 16 + 8) .leaf .leaf) .leaf)) (.node 24947 (3 * 16 + 5) (.node 24945 (3 * 16 + 5) (.node 24935 (1 * 16 + 13) .leaf .leaf) .leaf) (.node 25041 (13 * 16 + 6) (.node 25027 (3 * 16 + 8) .leaf .leaf) .leaf))) (.node 25381 (11 * 16 + 2) (.node 25201 (7 * 16 + 6) (.node 25171 (3 * 16 + 14) (.node 25159 (9 * 16 + 14) .leaf .leaf) (.node 25189 (9 * 16 + 5) .leaf .leaf)) (.node 25363 (3 * 16 + 8) (.node 25351 (15 * 16 + 2) .leaf .leaf) .leaf)) (.node 25413 (9 * 16 + 14) (.node 25411 (5 * 16 + 9) (.node 25393 (11 * 16 + 13) .leaf .leaf) .leaf) (.node 25425 (7 * 16 + 8) (.node 25415 (5 * 16 + 9) .leaf .leaf) .leaf)))))
private def witTree16_12 : WitTree := (.node 20937 (7 * 16 + 0) witTree16_10 witTree16_11)
private def witTree16_13 : WitTree := (.node 17265 (11 * 16 + 8) witTree16_9 witTree16_12)
private def witTree16_14 : WitTree := (.node 11527 (5 * 16 + 8) witTree16_6 witTree16_13)
private def witTree16_15 : WitTree := (.node 26669 (1 * 16 + 11) (.node 26149 (5 * 16 + 0) (.node 25891 (13 * 16 + 0) (.node 25639 (13 * 16 + 0) (.node 25445 (9 * 16 + 5) (.node 25441 (1 * 16 + 5) .leaf .leaf) (.node 25457 (11 * 16 + 13) .leaf .leaf)) (.node 25863 (15 * 16 + 2) (.node 25699 (13 * 16 + 6) .leaf .leaf) .leaf)) (.node 25953 (1 * 16 + 5) (.node 25895 (3 * 16 + 2) (.node 25893 (3 * 16 + 2) .leaf .leaf) (.node 25923 (13 * 16 + 6) .leaf .leaf)) (.node 26119 (15 * 16 + 2) (.node 25955 (9 * 16 + 13) .leaf .leaf) .leaf))) (.node 26405 (11 * 16 + 2) (.node 26373 (11 * 16 + 2) (.node 26209 (5 * 16 + 6) (.node 26179 (13 * 16 + 9) .leaf .leaf) (.node 26371 (1 * 16 + 8) .leaf .leaf)) (.node 26401 (5 * 16 + 0) (.node 26375 (15 * 16 + 2) .leaf .leaf) .leaf)) (.node 26465 (1 * 16 + 5) (.node 26435 (13 * 16 + 9) (.node 26433 (1 * 16 + 6) .leaf .leaf) .leaf) (.node 26667 (1 * 16 + 11) (.node 26663 (1 * 16 + 11) .leaf .leaf) .leaf)))) (.node 27909 (1 * 16 + 8) (.node 27073 (1 * 16 + 6) (.node 26821 (9 * 16 + 14) (.node 26765 (7 * 16 + 13) (.node 26681 (5 * 16 + 11) .leaf .leaf) (.node 26777 (13 * 16 + 3) .leaf .leaf)) (.node 27025 (3 * 16 + 8) (.node 26949 (7 * 16 + 8) .leaf .leaf) .leaf)) (.node 27409 (9 * 16 + 14) (.node 27177 (9 * 16 + 3) (.node 27147 (15 * 16 + 3) .leaf .leaf) (.node 27185 (7 * 16 + 13) .leaf .leaf)) (.node 27655 (15 * 16 + 2) (.node 27457 (1 * 16 + 6) .leaf .leaf) .leaf))) (.node 28771 (1 * 16 + 12) (.node 28699 (1 * 16 + 12) (.node 28163 (1 * 16 + 9) (.node 27969 (15 * 16 + 0) .leaf .leaf) (.node 28225 (15 * 16 + 0) .leaf .leaf)) (.node 28755 (1 * 16 + 12) (.node 28723 (1 * 16 + 12) .leaf .leaf) .leaf)) (.node 28825 (3 * 16 + 14) (.node 28787 (1 * 16 + 12) (.node 28785 (1 * 16 + 12) .leaf .leaf) .leaf) (.node 28963 (7 * 16 + 0) (.node 28881 (3 * 16 + 14) .leaf .leaf) .leaf)))))
private def witTree16_16 : WitTree := (.node 33435 (1 * 16 + 15) (.node 29473 (15 * 16 + 0) (.node 29233 (9 * 16 + 12) (.node 29121 (5 * 16 + 14) (.node 29027 (11 * 16 + 5) (.node 29025 (3 * 16 + 13) .leaf .leaf) (.node 29059 (5 * 16 + 14) .leaf .leaf)) (.node 29203 (3 * 16 + 14) (.node 29195 (15 * 16 + 3) .leaf .leaf) .leaf)) (.node 29281 (9 * 16 + 12) (.node 29265 (13 * 16 + 12) (.node 29251 (13 * 16 + 12) .leaf .leaf) (.node 29267 (13 * 16 + 12) .leaf .leaf)) (.node 29443 (15 * 16 + 1) (.node 29297 (9 * 16 + 12) .leaf .leaf) .leaf))) (.node 33181 (1 * 16 + 15) (.node 32987 (1 * 16 + 15) (.node 29507 (15 * 16 + 1) (.node 29505 (15 * 16 + 0) .leaf .leaf) (.node 29537 (3 * 16 + 13) .leaf .leaf)) (.node 33179 (1 * 16 + 15) (.node 33005 (15 * 16 + 7) .leaf .leaf) .leaf)) (.node 33229 (15 * 16 + 8) (.node 33209 (15 * 16 + 8) (.node 33203 (1 * 16 + 15) .leaf .leaf) .leaf) (.node 33395 (11 * 16 + 9) (.node 33241 (15 * 16 + 8) .leaf .leaf) .leaf)))) (.node 33713 (15 * 16 + 9) (.node 33649 (5 * 16 + 6) (.node 33563 (1 * 16 + 15) (.node 33491 (1 * 16 + 15) (.node 33459 (11 * 16 + 9) .leaf .leaf) (.node 33507 (5 * 16 + 7) .leaf .leaf)) (.node 33587 (1 * 16 + 15) (.node 33565 (11 * 16 + 2) .leaf .leaf) .leaf)) (.node 33689 (15 * 16 + 9) (.node 33683 (1 * 16 + 15) (.node 33675 (1 * 16 + 15) .leaf .leaf) .leaf) (.node 33699 (7 * 16 + 9) (.node 33691 (1 * 16 + 15) .leaf .leaf) .leaf))) (.node 34189 (1 * 16 + 15) (.node 33997 (3 * 16 + 7) (.node 33949 (3 * 16 + 4) (.node 33715 (15 * 16 + 9) .leaf .leaf) (.node 33995 (3 * 16 + 1) .leaf .leaf)) (.node 34125 (3 * 16 + 10) (.node 34077 (5 * 16 + 0) .leaf .leaf) .leaf)) (.node 34205 (1 * 16 + 15) (.node 34201 (5 * 16 + 0) (.node 34197 (1 * 16 + 15) .leaf .leaf) .leaf) (.node 34249 (9 * 16 + 6) (.node 34245 (3 * 16 + 7) .leaf .leaf) .leaf)))))
private def witTree16_17 : WitTree := (.node 28995 (11 * 16 + 0) witTree16_15 witTree16_16)
private def witTree16_18 : WitTree := (.node 35867 (5 * 16 + 1) (.node 35269 (7 * 16 + 8) (.node 35101 (9 * 16 + 0) (.node 34629 (13 * 16 + 8) (.node 34499 (3 * 16 + 1) (.node 34443 (3 * 16 + 1) .leaf .leaf) (.node 34573 (3 * 16 + 10) .leaf .leaf)) (.node 35099 (7 * 16 + 3) (.node 34997 (9 * 16 + 5) .leaf .leaf) .leaf)) (.node 35219 (7 * 16 + 1) (.node 35149 (3 * 16 + 0) (.node 35129 (5 * 16 + 11) .leaf .leaf) (.node 35161 (5 * 16 + 6) .leaf .leaf)) (.node 35249 (3 * 16 + 15) (.node 35221 (9 * 16 + 7) .leaf .leaf) .leaf))) (.node 35609 (11 * 16 + 8) (.node 35537 (9 * 16 + 7) (.node 35355 (11 * 16 + 3) (.node 35281 (7 * 16 + 8) .leaf .leaf) (.node 35475 (9 * 16 + 7) .leaf .leaf)) (.node 35603 (7 * 16 + 1) (.node 35595 (3 * 16 + 0) .leaf .leaf) .leaf)) (.node 35715 (1 * 16 + 7) (.node 35665 (7 * 16 + 8) (.node 35611 (11 * 16 + 8) .leaf .leaf) .leaf) (.node 35731 (9 * 16 + 7) (.node 35729 (9 * 16 + 7) .leaf .leaf) .leaf)))) (.node 36245 (9 * 16 + 7) (.node 36121 (5 * 16 + 11) (.node 36037 (11 * 16 + 15) (.node 35917 (3 * 16 + 10) (.node 35869 (15 * 16 + 4) .leaf .leaf) (.node 35989 (11 * 16 + 4) .leaf .leaf)) (.node 36117 (9 * 16 + 0) (.node 36109 (5 * 16 + 11) .leaf .leaf) .leaf)) (.node 36173 (7 * 16 + 3) (.node 36165 (7 * 16 + 10) (.node 36125 (5 * 16 + 11) .leaf .leaf) (.node 36169 (5 * 16 + 6) .leaf .leaf)) (.node 36241 (13 * 16 + 0) (.node 36229 (1 * 16 + 7) .leaf .leaf) .leaf))) (.node 36979 (5 * 16 + 12) (.node 36483 (11 * 16 + 9) (.node 36293 (11 * 16 + 15) (.node 36289 (1 * 16 + 6) .leaf .leaf) (.node 36363 (5 * 16 + 1) .leaf .leaf)) (.node 36955 (15 * 16 + 6) (.node 36545 (11 * 16 + 9) .leaf .leaf) .leaf)) (.node 37043 (5 * 16 + 7) (.node 37021 (13 * 16 + 2) (.node 37019 (3 * 16 + 1) .leaf .leaf) .leaf) (.node 37081 (13 * 16 + 15) (.node 37049 (15 * 16 + 7) .leaf .leaf) .leaf)))))
private def witTree16_19 : WitTree := (.node 38045 (3 * 16 + 4) (.node 37553 (11 * 16 + 9) (.node 37403 (13 * 16 + 15) (.node 37283 (9 * 16 + 15) (.node 37259 (9 * 16 + 15) (.node 37225 (3 * 16 + 0) .leaf .leaf) (.node 37261 (13 * 16 + 8) .leaf .leaf)) (.node 37321 (9 * 16 + 6) (.node 37289 (7 * 16 + 0) .leaf .leaf) .leaf)) (.node 37529 (13 * 16 + 15) (.node 37515 (13 * 16 + 15) (.node 37427 (11 * 16 + 9) .leaf .leaf) (.node 37523 (3 * 16 + 1) .leaf .leaf)) (.node 37539 (7 * 16 + 9) (.node 37531 (13 * 16 + 15) .leaf .leaf) .leaf))) (.node 37793 (7 * 16 + 9) (.node 37763 (1 * 16 + 7) (.node 37643 (9 * 16 + 15) (.node 37555 (11 * 16 + 9) .leaf .leaf) (.node 37667 (9 * 16 + 15) .leaf .leaf)) (.node 37771 (9 * 16 + 15) (.node 37769 (7 * 16 + 9) .leaf .leaf) .leaf)) (.node 38029 (13 * 16 + 2) (.node 37917 (15 * 16 + 4) (.node 37795 (7 * 16 + 9) .leaf .leaf) .leaf) (.node 38041 (3 * 16 + 4) (.node 38037 (3 * 16 + 4) .leaf .leaf) .leaf)))) (.node 39061 (5 * 16 + 2) (.node 38665 (3 * 16 + 10) (.node 38285 (9 * 16 + 15) (.node 38277 (1 * 16 + 7) (.node 38157 (13 * 16 + 8) .leaf .leaf) (.node 38281 (9 * 16 + 15) .leaf .leaf)) (.node 38537 (13 * 16 + 15) (.node 38531 (5 * 16 + 7) .leaf .leaf) .leaf)) (.node 38969 (15 * 16 + 5) (.node 38941 (15 * 16 + 4) (.node 38939 (15 * 16 + 4) .leaf .leaf) .leaf) (.node 39059 (5 * 16 + 7) (.node 39001 (5 * 16 + 12) .leaf .leaf) .leaf))) (.node 39299 (15 * 16 + 1) (.node 39181 (13 * 16 + 11) (.node 39121 (5 * 16 + 7) (.node 39089 (11 * 16 + 4) .leaf .leaf) (.node 39179 (15 * 16 + 3) .leaf .leaf)) (.node 39241 (3 * 16 + 0) (.node 39209 (13 * 16 + 11) .leaf .leaf) .leaf)) (.node 39361 (1 * 16 + 6) (.node 39329 (11 * 16 + 15) (.node 39301 (5 * 16 + 8) .leaf .leaf) .leaf) (.node 39443 (11 * 16 + 9) (.node 39435 (15 * 16 + 3) .leaf .leaf) .leaf)))))
private def witTree16_20 : WitTree := (.node 37097 (13 * 16 + 5) witTree16_18 witTree16_19)
private def witTree16_21 : WitTree := (.node 34253 (3 * 16 + 7) witTree16_17 witTree16_20)
private def witTree16_22 : WitTree := (.node 41141 (1 * 16 + 13) (.node 39965 (15 * 16 + 4) (.node 39691 (3 * 16 + 0) (.node 39571 (5 * 16 + 7) (.node 39555 (5 * 16 + 7) (.node 39451 (15 * 16 + 4) .leaf .leaf) (.node 39569 (11 * 16 + 9) .leaf .leaf)) (.node 39689 (3 * 16 + 0) (.node 39683 (15 * 16 + 1) .leaf .leaf) .leaf)) (.node 39955 (11 * 16 + 4) (.node 39811 (1 * 16 + 7) (.node 39809 (1 * 16 + 7) .leaf .leaf) (.node 39949 (1 * 16 + 10) .leaf .leaf)) (.node 39961 (1 * 16 + 10) (.node 39957 (11 * 16 + 4) .leaf .leaf) .leaf))) (.node 40205 (13 * 16 + 11) (.node 40085 (11 * 16 + 4) (.node 40069 (5 * 16 + 2) (.node 40067 (5 * 16 + 7) .leaf .leaf) (.node 40081 (11 * 16 + 4) .leaf .leaf)) (.node 40201 (1 * 16 + 8) (.node 40197 (1 * 16 + 8) .leaf .leaf) .leaf)) (.node 41117 (1 * 16 + 13) (.node 40325 (1 * 16 + 7) (.node 40321 (1 * 16 + 7) .leaf .leaf) .leaf) (.node 41139 (1 * 16 + 13) (.node 41133 (1 * 16 + 13) .leaf .leaf) .leaf)))) (.node 41573 (13 * 16 + 5) (.node 41369 (11 * 16 + 7) (.node 41267 (1 * 16 + 13) (.node 41187 (11 * 16 + 15) (.node 41145 (15 * 16 + 7) .leaf .leaf) (.node 41189 (5 * 16 + 13) .leaf .leaf)) (.node 41363 (7 * 16 + 1) (.node 41273 (11 * 16 + 13) .leaf .leaf) .leaf)) (.node 41395 (13 * 16 + 0) (.node 41385 (7 * 16 + 0) (.node 41379 (5 * 16 + 8) .leaf .leaf) (.node 41393 (5 * 16 + 0) .leaf .leaf)) (.node 41525 (7 * 16 + 15) (.node 41401 (15 * 16 + 8) .leaf .leaf) .leaf))) (.node 41777 (5 * 16 + 0) (.node 41697 (3 * 16 + 7) (.node 41649 (9 * 16 + 5) (.node 41619 (3 * 16 + 1) .leaf .leaf) (.node 41667 (13 * 16 + 15) .leaf .leaf)) (.node 41749 (9 * 16 + 0) (.node 41747 (7 * 16 + 1) .leaf .leaf) .leaf)) (.node 41875 (7 * 16 + 1) (.node 41873 (9 * 16 + 7) (.node 41859 (7 * 16 + 1) .leaf .leaf) .leaf) (.node 41905 (5 * 16 + 0) (.node 41889 (5 * 16 + 0) .leaf .leaf) .leaf)))))
private def witTree16_23 : WitTree := (.node 45233 (1 * 16 + 12) (.node 43425 (7 * 16 + 8) (.node 43185 (7 * 16 + 15) (.node 43053 (15 * 16 + 5) (.node 42565 (3 * 16 + 10) (.node 42563 (13 * 16 + 15) .leaf .leaf) (.node 42757 (1 * 16 + 8) .leaf .leaf)) (.node 43173 (9 * 16 + 5) (.node 43065 (5 * 16 + 11) .leaf .leaf) .leaf)) (.node 43313 (5 * 16 + 11) (.node 43289 (11 * 16 + 13) (.node 43205 (7 * 16 + 15) .leaf .leaf) (.node 43305 (5 * 16 + 11) .leaf .leaf)) (.node 43409 (7 * 16 + 8) (.node 43321 (5 * 16 + 11) .leaf .leaf) .leaf))) (.node 45113 (15 * 16 + 5) (.node 44305 (7 * 16 + 10) (.node 44101 (9 * 16 + 0) (.node 43441 (7 * 16 + 8) .leaf .leaf) (.node 44293 (1 * 16 + 8) .leaf .leaf)) (.node 45107 (1 * 16 + 12) (.node 45085 (15 * 16 + 4) .leaf .leaf) .leaf)) (.node 45209 (3 * 16 + 4) (.node 45203 (3 * 16 + 1) (.node 45155 (11 * 16 + 15) .leaf .leaf) .leaf) (.node 45225 (3 * 16 + 7) (.node 45219 (5 * 16 + 13) .leaf .leaf) .leaf)))) (.node 45699 (15 * 16 + 1) (.node 45449 (3 * 16 + 7) (.node 45347 (9 * 16 + 13) (.node 45241 (3 * 16 + 4) (.node 45235 (1 * 16 + 12) .leaf .leaf) (.node 45281 (3 * 16 + 7) .leaf .leaf)) (.node 45443 (15 * 16 + 1) (.node 45353 (3 * 16 + 13) .leaf .leaf) .leaf)) (.node 45481 (7 * 16 + 0) (.node 45475 (5 * 16 + 8) (.node 45473 (5 * 16 + 8) .leaf .leaf) .leaf) (.node 45617 (13 * 16 + 5) (.node 45587 (13 * 16 + 15) .leaf .leaf) .leaf))) (.node 45953 (1 * 16 + 7) (.node 45745 (9 * 16 + 12) (.node 45715 (3 * 16 + 1) (.node 45713 (13 * 16 + 15) .leaf .leaf) (.node 45729 (13 * 16 + 5) .leaf .leaf)) (.node 45857 (13 * 16 + 8) (.node 45827 (15 * 16 + 1) .leaf .leaf) .leaf)) (.node 46099 (1 * 16 + 10) (.node 45985 (13 * 16 + 8) (.node 45955 (15 * 16 + 1) .leaf .leaf) .leaf) (.node 46341 (15 * 16 + 2) (.node 46101 (1 * 16 + 10) .leaf .leaf) .leaf)))))
private def witTree16_24 : WitTree := (.node 42261 (7 * 16 + 10) witTree16_22 witTree16_23)
private def witTree16_25 : WitTree := (.node 49605 (1 * 16 + 14) (.node 47401 (13 * 16 + 11) (.node 47249 (7 * 16 + 15) (.node 47145 (1 * 16 + 11) (.node 47117 (1 * 16 + 11) (.node 46849 (1 * 16 + 8) .leaf .leaf) (.node 47129 (1 * 16 + 11) .leaf .leaf)) (.node 47161 (1 * 16 + 11) (.node 47153 (1 * 16 + 11) .leaf .leaf) .leaf)) (.node 47365 (15 * 16 + 2) (.node 47281 (11 * 16 + 4) (.node 47265 (11 * 16 + 15) .leaf .leaf) (.node 47297 (5 * 16 + 13) .leaf .leaf)) (.node 47393 (13 * 16 + 11) (.node 47369 (3 * 16 + 13) .leaf .leaf) .leaf))) (.node 49485 (1 * 16 + 14) (.node 49357 (1 * 16 + 14) (.node 47521 (15 * 16 + 0) (.node 47489 (15 * 16 + 0) .leaf .leaf) (.node 49261 (1 * 16 + 14) .leaf .leaf)) (.node 49465 (11 * 16 + 8) (.node 49369 (1 * 16 + 14) .leaf .leaf) .leaf)) (.node 49521 (5 * 16 + 6) (.node 49513 (1 * 16 + 14) (.node 49497 (11 * 16 + 8) .leaf .leaf) .leaf) (.node 49561 (1 * 16 + 14) (.node 49549 (1 * 16 + 14) .leaf .leaf) .leaf)))) (.node 50573 (11 * 16 + 7) (.node 50017 (3 * 16 + 0) (.node 49625 (15 * 16 + 8) (.node 49613 (1 * 16 + 14) (.node 49609 (1 * 16 + 14) .leaf .leaf) (.node 49617 (7 * 16 + 8) .leaf .leaf)) (.node 49989 (3 * 16 + 0) (.node 49765 (3 * 16 + 0) .leaf .leaf) .leaf)) (.node 50505 (9 * 16 + 6) (.node 50377 (7 * 16 + 0) (.node 50317 (7 * 16 + 2) .leaf .leaf) (.node 50445 (11 * 16 + 2) .leaf .leaf)) (.node 50569 (7 * 16 + 0) (.node 50565 (3 * 16 + 15) .leaf .leaf) .leaf))) (.node 51257 (5 * 16 + 11) (.node 50949 (5 * 16 + 0) (.node 50633 (9 * 16 + 6) (.node 50625 (1 * 16 + 6) .leaf .leaf) (.node 50701 (5 * 16 + 0) .leaf .leaf)) (.node 51245 (15 * 16 + 5) (.node 51009 (11 * 16 + 8) .leaf .leaf) .leaf)) (.node 51397 (9 * 16 + 14) (.node 51289 (5 * 16 + 6) (.node 51277 (3 * 16 + 0) .leaf .leaf) .leaf) (.node 51469 (13 * 16 + 14) (.node 51409 (9 * 16 + 14) .leaf .leaf) .leaf)))))
private def witTree16_26 : WitTree := (.node 53361 (11 * 16 + 14) (.node 52357 (15 * 16 + 2) (.node 51601 (9 * 16 + 14) (.node 51537 (7 * 16 + 8) (.node 51529 (3 * 16 + 0) (.node 51525 (13 * 16 + 14) .leaf .leaf) (.node 51533 (13 * 16 + 14) .leaf .leaf)) (.node 51589 (9 * 16 + 14) (.node 51545 (11 * 16 + 8) .leaf .leaf) .leaf)) (.node 52033 (5 * 16 + 6) (.node 51653 (9 * 16 + 14) (.node 51649 (1 * 16 + 6) .leaf .leaf) (.node 51665 (7 * 16 + 8) .leaf .leaf)) (.node 52297 (5 * 16 + 6) (.node 52237 (15 * 16 + 3) .leaf .leaf) .leaf))) (.node 52609 (15 * 16 + 0) (.node 52493 (15 * 16 + 3) (.node 52485 (15 * 16 + 2) (.node 52417 (15 * 16 + 0) .leaf .leaf) (.node 52489 (11 * 16 + 8) .leaf .leaf)) (.node 52553 (5 * 16 + 6) (.node 52545 (5 * 16 + 6) .leaf .leaf) .leaf)) (.node 52745 (11 * 16 + 3) (.node 52673 (1 * 16 + 6) (.node 52613 (3 * 16 + 15) .leaf .leaf) .leaf) (.node 53337 (1 * 16 + 12) (.node 52801 (5 * 16 + 6) .leaf .leaf) .leaf)))) (.node 55369 (3 * 16 + 0) (.node 53641 (7 * 16 + 0) (.node 53465 (13 * 16 + 15) (.node 53449 (7 * 16 + 0) (.node 53401 (1 * 16 + 12) .leaf .leaf) (.node 53457 (5 * 16 + 7) .leaf .leaf)) (.node 53601 (13 * 16 + 14) (.node 53577 (3 * 16 + 0) .leaf .leaf) .leaf)) (.node 54049 (13 * 16 + 14) (.node 53705 (7 * 16 + 0) (.node 53697 (7 * 16 + 0) .leaf .leaf) .leaf) (.node 55345 (11 * 16 + 14) (.node 55321 (1 * 16 + 11) .leaf .leaf) .leaf))) (.node 55617 (15 * 16 + 0) (.node 55489 (15 * 16 + 0) (.node 55385 (1 * 16 + 11) (.node 55377 (5 * 16 + 12) .leaf .leaf) (.node 55441 (9 * 16 + 12) .leaf .leaf)) (.node 55561 (13 * 16 + 14) (.node 55505 (5 * 16 + 7) .leaf .leaf) .leaf)) (.node 55745 (15 * 16 + 0) (.node 55681 (15 * 16 + 0) (.node 55625 (3 * 16 + 0) .leaf .leaf) .leaf) (.node 56065 (15 * 16 + 0) (.node 55817 (1 * 16 + 9) .leaf .leaf) .leaf)))))
private def witTree16_27 : WitTree := (.node 51481 (11 * 16 + 8) witTree16_25 witTree16_26)
private def witTree16_28 : WitTree := (.node 46595 (15 * 16 + 1) witTree16_24 witTree16_27)
private def witTree16_29 : WitTree := (.node 39449 (11 * 16 + 3) witTree16_21 witTree16_28)
private def witTree16_30 : WitTree := (.node 25427 (7 * 16 + 1) witTree16_14 witTree16_29)
private def witTree16 : WitTree := witTree16_30

private def applyZ16Aux (u t m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if m.testBit ((u * k + t) % 16) then acc + 2 ^ k else acc
    applyZ16Aux u t m k acc'

private def applyZ16 (u t m : Nat) : Nat := applyZ16Aux u t m 16 0

private theorem applyZ16_eq_mask16 (u t : Nat) (E : Fin 16 → Bool) :
    applyZ16 u t (mask16 E) =
    mask16 (fun x : Fin 16 => E ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩) := by
  have haux : ∀ k (hk : k ≤ 16) (acc : Nat),
      applyZ16Aux u t (mask16 E) k acc =
      mask16Aux (fun x : Fin 16 => E ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩) k hk + acc := by
    intro k
    induction k with
    | zero => intro _ acc; simp [applyZ16Aux, mask16Aux]
    | succ k ih =>
      intro hk acc
      unfold applyZ16Aux mask16Aux
      dsimp only
      rw [mask16_bit E ⟨(u * k + t) % 16, Nat.mod_lt _ (by decide)⟩]
      rw [ih (by omega)]
      cases E ⟨(u * k + t) % 16, Nat.mod_lt _ (by decide)⟩ <;> simp <;> omega
  have h := haux 16 (Nat.le_refl 16) 0
  simpa [applyZ16, mask16] using h

private def checkOrb16 (cnt m : Nat) : Bool :=
  match witLookup witTree16 m with
  | none => false
  | some code =>
    let u := code / 16
    let t := code % 16
    (u % 2 == 1) && (u < 16) && orbits16.contains (cnt, applyZ16 u t m)

private theorem dfsAll_Z16_orbits : dfsAll byMax16 7 checkOrb16 15 1 1 1 = true := by decide

private def adjZ32At (mE o : Nat) : Nat :=
  (List.range 16).foldl (fun acc a =>
    if mE.testBit a then
      (List.range 16).foldl (fun acc2 k =>
        if mE.testBit ((a + 2 * k + 1) % 16) then
          let o1 := (a + k) % 16
          let o2 := (a + 3 * k + 1) % 16
          let acc3 := if o == o1 then acc2 ||| (1 <<< o2) else acc2
          if o == o2 then acc3 ||| (1 <<< o1) else acc3
        else acc2) acc
    else acc) 0

private def mkAdjZ32 (mE : Nat) : List Nat :=
  (List.range 16).map (adjZ32At mE)

private theorem testBit_one_shl_eq {a b : Nat} (h : (1 <<< a).testBit b = true) : b = a := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
  have hle : a ≤ b := of_decide_eq_true h.1
  cases hd : b - a with
  | zero => omega
  | succ d =>
    have hf : (1 : Nat).testBit (d + 1) = false := by simp [Nat.testBit_succ]
    rw [hd, hf] at h; cases h.2

private theorem adjZ32At_sound (E O : Fin 16 → Bool) (S : Fin 32 → Bool)
    (hE : ∀ x : Fin 16, E x = S ⟨2 * x.val, by omega⟩)
    (hO : ∀ x : Fin 16, O x = S ⟨2 * x.val + 1, by omega⟩)
    (hfree : Z32.AP4Free S)
    (p : Nat) (hp : p < 16) (q : Fin 16)
    (hOp : O ⟨p, hp⟩ = true)
    (hbit : (adjZ32At (mask16 E) p).testBit q.val = true) : O q = false := by
  have hstep_inner : ∀ (mE : Nat) (a : Nat) (l : List Nat) (init : Nat),
      (l.foldl (fun acc2 k =>
        if mE.testBit ((a + 2 * k + 1) % 16) then
          let o1 := (a + k) % 16
          let o2 := (a + 3 * k + 1) % 16
          let acc3 := if p == o1 then acc2 ||| (1 <<< o2) else acc2
          if p == o2 then acc3 ||| (1 <<< o1) else acc3
        else acc2) init).testBit q.val = true →
      init.testBit q.val = true ∨
      ∃ k ∈ l, mE.testBit ((a + 2 * k + 1) % 16) = true ∧
        ((p = (a + k) % 16 ∧ q.val = (a + 3 * k + 1) % 16) ∨
         (p = (a + 3 * k + 1) % 16 ∧ q.val = (a + k) % 16)) := by
    intro mE a l
    induction l with
    | nil => intro init h; exact Or.inl h
    | cons k ks ih =>
      intro init h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨k', hk', hmem, hpair⟩
      · split at h1
        · rename_i hm
          split at h1
          · rename_i hpo2
            rw [Nat.testBit_or, Bool.or_eq_true] at h1
            rcases h1 with h1 | h1
            · split at h1
              · rename_i hpo1
                rw [Nat.testBit_or, Bool.or_eq_true] at h1
                rcases h1 with h1 | h1
                · exact Or.inl h1
                · exact Or.inr ⟨k, List.mem_cons_self, hm, Or.inl ⟨beq_iff_eq.mp hpo1, testBit_one_shl_eq h1⟩⟩
              · exact Or.inl h1
            · exact Or.inr ⟨k, List.mem_cons_self, hm, Or.inr ⟨beq_iff_eq.mp hpo2, testBit_one_shl_eq h1⟩⟩
          · split at h1
            · rename_i hpo1
              rw [Nat.testBit_or, Bool.or_eq_true] at h1
              rcases h1 with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨k, List.mem_cons_self, hm, Or.inl ⟨beq_iff_eq.mp hpo1, testBit_one_shl_eq h1⟩⟩
            · exact Or.inl h1
        · exact Or.inl h1
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hmem, hpair⟩
  have hstep_outer : ∀ (l : List Nat) (init : Nat),
      (l.foldl (fun acc a =>
        if (mask16 E).testBit a then
          (List.range 16).foldl (fun acc2 k =>
            if (mask16 E).testBit ((a + 2 * k + 1) % 16) then
              let o1 := (a + k) % 16
              let o2 := (a + 3 * k + 1) % 16
              let acc3 := if p == o1 then acc2 ||| (1 <<< o2) else acc2
              if p == o2 then acc3 ||| (1 <<< o1) else acc3
            else acc2) acc
        else acc) init).testBit q.val = true →
      init.testBit q.val = true ∨
      ∃ a ∈ l, ∃ k ∈ List.range 16,
        (mask16 E).testBit a = true ∧
        (mask16 E).testBit ((a + 2 * k + 1) % 16) = true ∧
        ((p = (a + k) % 16 ∧ q.val = (a + 3 * k + 1) % 16) ∨
         (p = (a + 3 * k + 1) % 16 ∧ q.val = (a + k) % 16)) := by
    intro l
    induction l with
    | nil => intro init h; exact Or.inl h
    | cons a as ih =>
      intro init h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨a', ha', k', hk', h1, h2, hp'⟩
      · split at h1
        · rename_i hma
          rcases hstep_inner (mask16 E) a (List.range 16) init h1 with h2 | ⟨k, hk, hmk, hpair⟩
          · exact Or.inl h2
          · exact Or.inr ⟨a, List.mem_cons_self, k, hk, hma, hmk, hpair⟩
        · exact Or.inl h1
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', k', hk', h1, h2, hp'⟩
  rcases hstep_outer (List.range 16) 0 hbit with h0 | ⟨a, ha, k, hk, hma, hmk, hpair⟩
  · simp at h0
  · have ha16 : a < 16 := List.mem_range.mp ha
    have hk16 : k < 16 := List.mem_range.mp hk
    cases hOq : O q
    · rfl
    · exfalso
      have hEa : E ⟨a, ha16⟩ = true := by rw [← mask16_bit E ⟨a, ha16⟩]; exact hma
      have hEb : E ⟨(a + 2 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩ = true := by
        rw [← mask16_bit E ⟨(a + 2 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩]; exact hmk
      have hOo1 : O ⟨(a + k) % 16, Nat.mod_lt _ (by decide)⟩ = true := by
        rcases hpair with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
        · have : (⟨(a + k) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨p, hp⟩ := Fin.ext hp1.symm
          rw [this]; exact hOp
        · have : (⟨(a + k) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = q := Fin.ext hq1.symm
          rw [this]; exact hOq
      have hOo2 : O ⟨(a + 3 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩ = true := by
        rcases hpair with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
        · have : (⟨(a + 3 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = q := Fin.ext hq2.symm
          rw [this]; exact hOq
        · have : (⟨(a + 3 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨p, hp⟩ := Fin.ext hp2.symm
          rw [this]; exact hOp
      let t0 : Fin 32 := ⟨2 * a, by omega⟩
      let g : Fin 32 := ⟨2 * k + 1, by omega⟩
      have ht1 : Z32.mul t0 g = ⟨2 * ((a + k) % 16) + 1, by omega⟩ := by
        apply Fin.ext; simp only [Z32, cyclicGroup, t0, g]; omega
      have ht2 : Z32.mul (Z32.mul t0 g) g = ⟨2 * ((a + 2 * k + 1) % 16), by omega⟩ := by
        rw [ht1]; apply Fin.ext; simp only [Z32, cyclicGroup, g]; omega
      have ht3 : Z32.mul (Z32.mul (Z32.mul t0 g) g) g = ⟨2 * ((a + 3 * k + 1) % 16) + 1, by omega⟩ := by
        rw [ht2]; apply Fin.ext; simp only [Z32, cyclicGroup, g]; omega
      apply hfree
      refine ⟨t0, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hE ⟨a, ha16⟩]; exact hEa
      · rw [ht1, ← hO ⟨(a + k) % 16, Nat.mod_lt _ (by decide)⟩]; exact hOo1
      · rw [ht2, ← hE ⟨(a + 2 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩]; exact hEb
      · rw [ht3, ← hO ⟨(a + 3 * k + 1) % 16, Nat.mod_lt _ (by decide)⟩]; exact hOo2
      · intro h; rw [ht1] at h; have := congrArg Fin.val h; simp [t0] at this; omega
      · intro h; rw [ht2] at h; have := congrArg Fin.val h; simp [t0] at this; omega
      · intro h; rw [ht3] at h; have := congrArg Fin.val h; simp [t0] at this; omega
      · intro h; rw [ht2, ht1] at h; have := congrArg Fin.val h; simp at this; omega
      · intro h; rw [ht3, ht1] at h; have := congrArg Fin.val h; simp at this; omega
      · intro h; rw [ht3, ht2] at h; have := congrArg Fin.val h; simp at this; omega

private theorem orb16_0 : dfsNoO byMax16 (mkAdjZ32 439) 7 16 0 0 0 0 = true := by decide
private theorem orb16_1 : dfsNoO byMax16 (mkAdjZ32 823) 7 16 0 0 0 0 = true := by decide
private theorem orb16_2 : dfsNoO byMax16 (mkAdjZ32 827) 7 16 0 0 0 0 = true := by decide
private theorem orb16_3 : dfsNoO byMax16 (mkAdjZ32 871) 7 16 0 0 0 0 = true := by decide
private theorem orb16_4 : dfsNoO byMax16 (mkAdjZ32 1261) 7 16 0 0 0 0 = true := by decide
private theorem orb16_5 : dfsNoO byMax16 (mkAdjZ32 1335) 7 16 0 0 0 0 = true := by decide
private theorem orb16_6 : dfsNoO byMax16 (mkAdjZ32 1389) 7 16 0 0 0 0 = true := by decide
private theorem orb16_7 : dfsNoO byMax16 (mkAdjZ32 1437) 7 16 0 0 0 0 = true := by decide
private theorem orb16_8 : dfsNoO byMax16 (mkAdjZ32 1447) 7 16 0 0 0 0 = true := by decide
private theorem orb16_9 : dfsNoO byMax16 (mkAdjZ32 1453) 7 16 0 0 0 0 = true := by decide
private theorem orb16_10 : dfsNoO byMax16 (mkAdjZ32 1591) 7 16 0 0 0 0 = true := by decide
private theorem orb16_11 : dfsNoO byMax16 (mkAdjZ32 1639) 7 16 0 0 0 0 = true := by decide
private theorem orb16_12 : dfsNoO byMax16 (mkAdjZ32 1815) 7 16 0 0 0 0 = true := by decide
private theorem orb16_13 : dfsNoO byMax16 (mkAdjZ32 1831) 7 16 0 0 0 0 = true := by decide
private theorem orb16_14 : dfsNoO byMax16 (mkAdjZ32 2461) 7 16 0 0 0 0 = true := by decide
private theorem orb16_15 : dfsNoO byMax16 (mkAdjZ32 2843) 7 16 0 0 0 0 = true := by decide
private theorem orb16_16 : dfsNoO byMax16 (mkAdjZ32 2859) 7 16 0 0 0 0 = true := by decide
private theorem orb16_17 : dfsNoO byMax16 (mkAdjZ32 1847) 6 16 0 0 0 0 = true := by decide
private theorem orb16_18 : dfsNoO byMax16 (mkAdjZ32 2875) 6 16 0 0 0 0 = true := by decide
private theorem allOrb16_refuted :
    orbits16.all (fun (cnt, mE) => dfsNoO byMax16 (mkAdjZ32 mE) (14 - cnt) 16 0 0 0 0) = true := by
  simp only [orbits16, List.all_cons, List.all_nil, orb16_0, orb16_1, orb16_2, orb16_3, orb16_4, orb16_5, orb16_6, orb16_7, orb16_8, orb16_9, orb16_10, orb16_11, orb16_12, orb16_13, orb16_14, orb16_15, orb16_16, orb16_17, orb16_18, Bool.and_self]

private def oddInv32 (u : Nat) : Nat :=
  match u with
  | 1 => 1 | 3 => 11 | 5 => 13 | 7 => 23
  | 9 => 25 | 11 => 3 | 13 => 5 | 15 => 15
  | _ => 1

private theorem oddInv32_mul (u : Nat) (hodd : u % 2 = 1) (hlt : u < 16) :
    (u * oddInv32 u) % 32 = 1 := by
  have h : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem z32_coset_ap4Free (S : Fin 32 → Bool) (hfree : Z32.AP4Free S)
    (r : Nat) (hr : r < 2) :
    Z16.AP4Free (fun x : Fin 16 => S ⟨2 * x.val + r, by omega⟩) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  let a' : Fin 32 := ⟨2 * a.val + r, by omega⟩
  let g' : Fin 32 := ⟨2 * g.val, by omega⟩
  have hstep : ∀ x : Fin 16,
      Z32.mul ⟨2 * x.val + r, by omega⟩ g' = ⟨2 * (Z16.mul x g).val + r, by omega⟩ := by
    intro x; apply Fin.ext; simp only [Z32, Z16, cyclicGroup, g']; omega
  have ht1 := hstep a
  have ht2 : Z32.mul (Z32.mul a' g') g' = ⟨2 * (Z16.mul (Z16.mul a g) g).val + r, by omega⟩ := by
    rw [ht1]; exact hstep _
  have ht3 : Z32.mul (Z32.mul (Z32.mul a' g') g') g' =
      ⟨2 * (Z16.mul (Z16.mul (Z16.mul a g) g) g).val + r, by omega⟩ := by
    rw [ht2]; exact hstep _
  have hinj : ∀ x y : Fin 16,
      (⟨2 * x.val + r, by omega⟩ : Fin 32) = ⟨2 * y.val + r, by omega⟩ → x = y := by
    intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
  apply hfree
  refine ⟨a', g', m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1]; exact m1
  · rw [ht2]; exact m2
  · rw [ht3]; exact m3
  · rw [ht1]; intro h; exact d01 (hinj _ _ h)
  · rw [ht2]; intro h; exact d02 (hinj _ _ h)
  · rw [ht3]; intro h; exact d03 (hinj _ _ h)
  · intro h; exact d12 (hinj _ _ (ht1.symm.trans (h.trans ht2)))
  · intro h; exact d13 (hinj _ _ (ht1.symm.trans (h.trans ht3)))
  · intro h; exact d23 (hinj _ _ (ht2.symm.trans (h.trans ht3)))

private theorem z32_affine_equiv (u s : Nat) (hodd : u % 2 = 1) (hlt : u < 16)
    (S : Fin 32 → Bool) (hfree : Z32.AP4Free S) :
    Z32.AP4Free (fun z : Fin 32 => S ⟨(u * z.val + s) % 32, Nat.mod_lt _ (by decide)⟩) ∧
    subsetCard (fun z : Fin 32 => S ⟨(u * z.val + s) % 32, Nat.mod_lt _ (by decide)⟩) = subsetCard S := by
  let uI := oddInv32 u
  let f : Fin 32 → Fin 32 := fun z => ⟨(u * z.val + s) % 32, Nat.mod_lt _ (by decide)⟩
  let fInv : Fin 32 → Fin 32 := fun w => ⟨(uI * (w.val + 32 - s % 32)) % 32, Nat.mod_lt _ (by decide)⟩
  have hu : (u * uI) % 32 = 1 := oddInv32_mul u hodd hlt
  have hleft : ∀ z : Fin 32, fInv (f z) = z := by
    intro z
    apply Fin.ext
    change (uI * ((u * z.val + s) % 32 + 32 - s % 32)) % 32 = z.val
    have h1 : ((u * z.val + s) % 32 + 32 - s % 32) % 32 = (u * z.val) % 32 := by omega
    rw [Nat.mul_mod, h1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm uI u, Nat.mul_mod, hu]
    have hz := z.isLt
    simp [Nat.mod_eq_of_lt hz]
  have hright : ∀ w : Fin 32, f (fInv w) = w := by
    intro w
    apply Fin.ext
    change (u * ((uI * (w.val + 32 - s % 32)) % 32) + s) % 32 = w.val
    have h1 : (u * ((uI * (w.val + 32 - s % 32)) % 32)) % 32 = (w.val + 32 - s % 32) % 32 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hu]
      simp
    rw [Nat.add_mod, h1]
    have hw := w.isLt
    omega
  have hpres : ∀ a g : Fin 32, ∃ g' : Fin 32,
      f (Z32.mul a g) = Z32.mul (f a) g' ∧
      f (Z32.mul (Z32.mul a g) g) = Z32.mul (Z32.mul (f a) g') g' ∧
      f (Z32.mul (Z32.mul (Z32.mul a g) g) g) = Z32.mul (Z32.mul (Z32.mul (f a) g') g') g' := by
    intro a g
    let g' : Fin 32 := ⟨(u * g.val) % 32, Nat.mod_lt _ (by decide)⟩
    have hstep : ∀ x : Fin 32, f (Z32.mul x g) = Z32.mul (f x) g' := by
      intro x
      apply Fin.ext
      change (u * ((x.val + g.val) % 32) + s) % 32 = ((u * x.val + s) % 32 + (u * g.val) % 32) % 32
      have h1 : (u * ((x.val + g.val) % 32)) % 32 = (u * x.val + u * g.val) % 32 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [Nat.add_mod, h1]
      omega
    refine ⟨g', hstep a, ?_, ?_⟩
    · rw [hstep, hstep]
    · rw [hstep, hstep, hstep]
  exact ap4Free_comp_equiv Z32 f fInv hleft hright hpres hfree

private theorem card_z32_even_odd (S : Fin 32 → Bool) :
    subsetCard S =
      subsetCard (fun x : Fin 16 => S ⟨2 * x.val, by omega⟩) +
      subsetCard (fun x : Fin 16 => S ⟨2 * x.val + 1, by omega⟩) :=
  card_split_32 (fun x => ⟨2 * x.val, by omega⟩) (fun x => ⟨2 * x.val + 1, by omega⟩)
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun x y h => by have := congrArg Fin.val h; simp at this; omega)
    (fun z => by
      by_cases h : z.val % 2 = 0
      · exact Or.inl ⟨⟨z.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
      · exact Or.inr ⟨⟨z.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩)
    S

/-- **Unconditional Kernel Upper Bound**: `alpha4(Z_32) ≤ 13`. -/
theorem upper_Z32_13 : Z32.UpperBound 13 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 13
  · exact hle
  · exfalso
    have hcardS : 14 ≤ subsetCard S := by omega
    have hex1 : ∃ S1 : Fin 32 → Bool, Z32.AP4Free S1 ∧ 14 ≤ subsetCard S1 ∧
        7 ≤ subsetCard (fun x : Fin 16 => S1 ⟨2 * x.val, by omega⟩) := by
      have hsp := card_z32_even_odd S
      by_cases hE : 7 ≤ subsetCard (fun x : Fin 16 => S ⟨2 * x.val, by omega⟩)
      · exact ⟨S, hfree, hcardS, hE⟩
      · have hO : 7 ≤ subsetCard (fun x : Fin 16 => S ⟨2 * x.val + 1, by omega⟩) := by omega
        have haff := z32_affine_equiv 1 1 (by decide) (by decide) S hfree
        refine ⟨fun z => S ⟨(1 * z.val + 1) % 32, Nat.mod_lt _ (by decide)⟩, haff.1, by rw [haff.2]; exact hcardS, ?_⟩
        have heq : (fun x : Fin 16 => S ⟨(1 * (2 * x.val) + 1) % 32, Nat.mod_lt _ (by decide)⟩) =
            (fun x : Fin 16 => S ⟨2 * x.val + 1, by omega⟩) := by
          funext x; congr 1; apply Fin.ext; simp; omega
        rw [heq]; exact hO
    obtain ⟨S1, hfree1, hcard1, hE1card⟩ := hex1
    obtain ⟨x0, hx0⟩ := exists_true_of_card_pos (show 0 < subsetCard (fun x : Fin 16 => S1 ⟨2 * x.val, by omega⟩) by omega)
    have haff2 := z32_affine_equiv 1 (2 * x0.val) (by decide) (by decide) S1 hfree1
    let S2 : Fin 32 → Bool := fun z => S1 ⟨(1 * z.val + 2 * x0.val) % 32, Nat.mod_lt _ (by decide)⟩
    have hfree2 : Z32.AP4Free S2 := haff2.1
    have hcard2 : 14 ≤ subsetCard S2 := by rw [haff2.2]; exact hcard1
    let E2 : Fin 16 → Bool := fun x => S2 ⟨2 * x.val, by omega⟩
    have hE2_0 : E2 ⟨0, by decide⟩ = true := by
      change S1 ⟨(1 * (2 * 0) + 2 * x0.val) % 32, Nat.mod_lt _ (by decide)⟩ = true
      have heq : (⟨(1 * (2 * 0) + 2 * x0.val) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
          ⟨2 * x0.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq]; exact hx0
    have hE2card : 7 ≤ subsetCard E2 := by
      let E1 : Fin 16 → Bool := fun y => S1 ⟨2 * y.val, by omega⟩
      have hfn : E2 = fun x : Fin 16 => E1 ⟨(x.val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩ := by
        funext x; dsimp only [E2, E1, S2]; congr 1; apply Fin.ext; simp; omega
      have hbij : subsetCard E2 = subsetCard E1 := by
        rw [hfn]
        exact subsetCard_comp_bij
          (fun x : Fin 16 => ⟨(x.val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩)
          (fun y : Fin 16 => ⟨(y.val + 16 - x0.val) % 16, Nat.mod_lt _ (by decide)⟩)
          (fun x => Fin.ext (by simp; omega))
          (fun y => Fin.ext (by simp; omega)) E1
      rw [hbij]; exact hE1card
    have hE2free : Z16.AP4Free E2 := by
      simpa [E2] using z32_coset_ap4Free S2 hfree2 0 (by decide)
    have hchkE2 : checkOrb16 (subsetCard E2) (mask16 E2) = true :=
      dfsAll_from1_sound byMax16 7 checkOrb16 E2 hE2_0
        (byMax_legal_of_ap4Free Z16 byMax16 byMax16_valid E2 hE2free)
        hE2card dfsAll_Z16_orbits
    unfold checkOrb16 at hchkE2
    cases hlu : witLookup witTree16 (mask16 E2) with
    | none => rw [hlu] at hchkE2; cases hchkE2
    | some code =>
      rw [hlu] at hchkE2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkE2
      obtain ⟨⟨hodd, hlt16⟩, hmemOrb⟩ := hchkE2
      let u := code / 16
      let t := code % 16
      have haff3 := z32_affine_equiv u (2 * t) hodd hlt16 S2 hfree2
      let S3 : Fin 32 → Bool := fun z => S2 ⟨(u * z.val + 2 * t) % 32, Nat.mod_lt _ (by decide)⟩
      have hfree3 : Z32.AP4Free S3 := haff3.1
      have hcard3 : 14 ≤ subsetCard S3 := by rw [haff3.2]; exact hcard2
      let E3 : Fin 16 → Bool := fun x => S3 ⟨2 * x.val, by omega⟩
      let O3 : Fin 16 → Bool := fun x => S3 ⟨2 * x.val + 1, by omega⟩
      have hE3fn : E3 = fun x : Fin 16 => E2 ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩ := by
        funext x; dsimp only [E3, E2, S3]; congr 1; apply Fin.ext
        change (u * (2 * x.val) + 2 * t) % 32 = 2 * ((u * x.val + t) % 16)
        have hfac : u * (2 * x.val) + 2 * t = 2 * (u * x.val + t) := by
          rw [← Nat.mul_assoc, Nat.mul_comm u 2, Nat.mul_assoc, ← Nat.mul_add]
        rw [hfac]; omega
      have hE3mask : mask16 E3 = applyZ16 u t (mask16 E2) := by
        rw [hE3fn, applyZ16_eq_mask16]
      have hE3card : subsetCard E3 = subsetCard E2 := by
        rw [hE3fn]
        let uI := oddInv32 u % 16
        have hu16 : (u * uI) % 16 = 1 := by
          have h32 := oddInv32_mul u hodd hlt16
          dsimp only [uI]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          omega
        exact subsetCard_comp_bij
          (fun x : Fin 16 => ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩)
          (fun y : Fin 16 => ⟨(uI * (y.val + 16 - t % 16)) % 16, Nat.mod_lt _ (by decide)⟩)
          (fun x => Fin.ext (by
            change (uI * ((u * x.val + t) % 16 + 16 - t % 16)) % 16 = x.val
            have h1 : ((u * x.val + t) % 16 + 16 - t % 16) % 16 = (u * x.val) % 16 := by omega
            rw [Nat.mul_mod, h1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm uI u, Nat.mul_mod, hu16]
            have hx := x.isLt; simp [Nat.mod_eq_of_lt hx]))
          (fun y => Fin.ext (by
            change (u * ((uI * (y.val + 16 - t % 16)) % 16) + t) % 16 = y.val
            have h1 : (u * ((uI * (y.val + 16 - t % 16)) % 16)) % 16 = (y.val + 16 - t % 16) % 16 := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hu16]; simp
            rw [Nat.add_mod, h1]; have hy := y.isLt; omega)) E2
      have hinOrb : (subsetCard E3, mask16 E3) ∈ orbits16 := by
        rw [hE3card, hE3mask]
        exact List.contains_iff_mem.mp hmemOrb
      have href : dfsNoO byMax16 (mkAdjZ32 (mask16 E3)) (14 - subsetCard E3) 16 0 0 0 0 = true :=
        List.all_eq_true.mp allOrb16_refuted (subsetCard E3, mask16 E3) hinOrb
      have hO3free : Z16.AP4Free O3 := z32_coset_ap4Free S3 hfree3 1 (by decide)
      have hO3card : 14 - subsetCard E3 ≤ subsetCard O3 := by
        have hsp := card_z32_even_odd S3
        dsimp only [E3, O3]; omega
      have hO3adj : ∀ (p : Nat) (hp : p < 16) (q : Fin 16),
          O3 ⟨p, hp⟩ = true → ((mkAdjZ32 (mask16 E3)).getD p 0).testBit q.val = true → O3 q = false := by
        intro p hp q hOp hbit
        have hget : (mkAdjZ32 (mask16 E3)).getD p 0 = adjZ32At (mask16 E3) p := by
          unfold mkAdjZ32
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
          rfl
        rw [hget] at hbit
        exact adjZ32At_sound E3 O3 S3 (fun _ => rfl) (fun _ => rfl) hfree3 p hp q hOp hbit
      exact dfsNoO_sound byMax16 (mkAdjZ32 (mask16 E3)) (14 - subsetCard E3) O3
        (byMax_legal_of_ap4Free Z16 byMax16 byMax16_valid O3 hO3free)
        hO3adj hO3card href

/-- **Exact maximum**: `alpha4(Z_32) = 13`. -/
theorem exact_Z32 : Z32.ExactMax 13 :=
  ⟨lowerBound_of_mask Z32 0xdb80d901 (by decide) (by decide), upper_Z32_13⟩

/-- **Exact maximum (Order-64 Group #6/11)**: `alpha4(Z_2 × Z_32) = 26`. -/
theorem exact_Z2xZ32 : Z2xZ32.ExactMax 26 :=
  exact_Z2xZ32_of_Z32 upper_Z32_13

/-- **Unconditional Upper Bound on `Z_64`**: `alpha4(Z_64) ≤ 26`. -/
theorem upper_Z64_26 : Z64.UpperBound 26 :=
  upper_Z64_26_of_Z32 upper_Z32_13

/-! ### 4. Exact Upper Bound `alpha4(Z_4 × Z_8) ≤ 16` → `Z_2 × Z_4 × Z_8 = 32` -/

private def Z2xZ8 : FinGroup 16 := prodGroup (cyclicGroup 2 (by decide)) Z8 (by decide)

private def byMax28 : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [(0, 1, 2)]
  | 4 => [(1, 2, 3)]
  | 5 => [(2, 3, 4), (0, 2, 3)]
  | 6 => [(0, 2, 4), (0, 1, 3), (3, 4, 5), (1, 3, 4), (0, 3, 5)]
  | 7 => [(0, 2, 5), (0, 5, 6), (1, 3, 5), (1, 2, 4), (0, 1, 6), (0, 1, 2), (4, 5, 6), (2, 4, 5), (1, 4, 6)]
  | 8 => []
  | 9 => []
  | 10 => [(3, 5, 8), (1, 3, 8), (1, 7, 8), (5, 7, 8)]
  | 11 => [(0, 2, 9), (0, 6, 9), (4, 6, 9), (2, 4, 9), (8, 9, 10)]
  | 12 => [(1, 3, 10), (1, 7, 10), (2, 6, 8), (5, 7, 10), (3, 5, 10), (9, 10, 11)]
  | 13 => [(2, 4, 11), (0, 2, 11), (3, 7, 9), (0, 6, 11), (4, 6, 11), (10, 11, 12), (8, 10, 11)]
  | 14 => [(0, 4, 10), (1, 3, 8), (1, 7, 8), (3, 5, 12), (1, 3, 12), (5, 7, 8), (3, 5, 8), (1, 7, 12), (5, 7, 12), (8, 10, 12), (8, 9, 11), (11, 12, 13), (9, 11, 12), (8, 11, 13)]
  | 15 => [(0, 2, 13), (0, 6, 13), (1, 5, 11), (2, 4, 9), (0, 2, 9), (4, 6, 13), (2, 4, 13), (0, 6, 9), (4, 6, 9), (8, 10, 13), (8, 13, 14), (9, 11, 13), (9, 10, 12), (8, 9, 14), (8, 9, 10), (12, 13, 14), (10, 12, 13), (9, 12, 14)]
  | _ => []

private theorem byMax28_valid : checkByMaxValid Z2xZ8 byMax28 = true := by decide

private def orbits28 : List (Nat × Nat) :=
  [(9, 5943), (9, 6003), (9, 6045), (9, 6105), (9, 6971), (9, 7091), (9, 10039), (9, 10099), (9, 13111), (10, 14135), (10, 14195)]

private def witTree28_0 : WitTree := (.node 14109 (((7 * 2 + 0) * 2 + 1) * 8 + 4) (.node 11067 (((3 * 2 + 0) * 2 + 0) * 8 + 5) (.node 7097 (((3 * 2 + 0) * 2 + 0) * 8 + 0) (.node 6105 (((1 * 2 + 0) * 2 + 0) * 8 + 0) (.node 6003 (((1 * 2 + 0) * 2 + 0) * 8 + 0) (.node 5943 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 6045 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf)) (.node 7067 (((3 * 2 + 0) * 2 + 0) * 8 + 0) (.node 6971 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 7091 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf))) (.node 7641 (((3 * 2 + 1) * 2 + 1) * 8 + 0) (.node 7539 (((3 * 2 + 1) * 2 + 1) * 8 + 0) (.node 7479 (((7 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 7581 (((7 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf)) (.node 10087 (((3 * 2 + 0) * 2 + 0) * 8 + 2) (.node 10039 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 10099 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf)))) (.node 13623 (((5 * 2 + 0) * 2 + 0) * 8 + 0) (.node 13111 (((1 * 2 + 0) * 2 + 0) * 8 + 0) (.node 11835 (((1 * 2 + 0) * 2 + 0) * 8 + 1) (.node 11187 (((3 * 2 + 0) * 2 + 0) * 8 + 5) .leaf .leaf) (.node 11955 (((1 * 2 + 0) * 2 + 0) * 8 + 1) .leaf .leaf)) (.node 13171 (((1 * 2 + 0) * 2 + 0) * 8 + 4) (.node 13115 (((3 * 2 + 0) * 2 + 0) * 8 + 5) .leaf .leaf) (.node 13235 (((3 * 2 + 0) * 2 + 0) * 8 + 1) .leaf .leaf))) (.node 13879 (((3 * 2 + 0) * 2 + 0) * 8 + 1) (.node 13725 (((5 * 2 + 0) * 2 + 0) * 8 + 0) (.node 13683 (((1 * 2 + 1) * 2 + 1) * 8 + 4) .leaf .leaf) (.node 13785 (((1 * 2 + 1) * 2 + 1) * 8 + 4) .leaf .leaf)) (.node 13939 (((3 * 2 + 0) * 2 + 0) * 8 + 1) (.node 13927 (((1 * 2 + 0) * 2 + 0) * 8 + 1) .leaf .leaf) (.node 14103 (((1 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf))))) (.node 14907 (((7 * 2 + 0) * 2 + 0) * 8 + 5) (.node 14193 (((1 * 2 + 0) * 2 + 1) * 8 + 4) (.node 14135 (((1 * 2 + 0) * 2 + 0) * 8 + 0) (.node 14131 (((1 * 2 + 0) * 2 + 1) * 8 + 0) (.node 14119 (((1 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf) (.node 14133 (((5 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf)) (.node 14169 (((3 * 2 + 0) * 2 + 1) * 8 + 0) (.node 14163 (((1 * 2 + 1) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 14179 (((3 * 2 + 0) * 2 + 1) * 8 + 5) .leaf .leaf))) (.node 14651 (((3 * 2 + 0) * 2 + 0) * 8 + 5) (.node 14229 (((3 * 2 + 0) * 2 + 1) * 8 + 4) (.node 14195 (((1 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 14289 (((3 * 2 + 1) * 2 + 0) * 8 + 4) .leaf .leaf)) (.node 14771 (((3 * 2 + 0) * 2 + 0) * 8 + 5) (.node 14747 (((1 * 2 + 0) * 2 + 0) * 8 + 3) .leaf .leaf) (.node 14777 (((1 * 2 + 0) * 2 + 0) * 8 + 3) .leaf .leaf)))) (.node 15267 (((3 * 2 + 1) * 2 + 0) * 8 + 5) (.node 15155 (((3 * 2 + 0) * 2 + 1) * 8 + 5) (.node 15131 (((1 * 2 + 0) * 2 + 1) * 8 + 0) (.node 15027 (((3 * 2 + 1) * 2 + 1) * 8 + 1) .leaf .leaf) (.node 15147 (((3 * 2 + 0) * 2 + 1) * 8 + 5) .leaf .leaf)) (.node 15163 (((3 * 2 + 0) * 2 + 0) * 8 + 5) (.node 15161 (((3 * 2 + 0) * 2 + 1) * 8 + 5) .leaf .leaf) (.node 15251 (((3 * 2 + 0) * 2 + 1) * 8 + 1) .leaf .leaf))) (.node 18381 (((7 * 2 + 0) * 2 + 0) * 8 + 2) (.node 15283 (((3 * 2 + 0) * 2 + 0) * 8 + 5) (.node 15281 (((1 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf) (.node 18279 (((7 * 2 + 0) * 2 + 0) * 8 + 2) .leaf .leaf)) (.node 19917 (((5 * 2 + 0) * 2 + 0) * 8 + 6) (.node 19815 (((5 * 2 + 0) * 2 + 0) * 8 + 6) .leaf .leaf) (.node 21303 (((1 * 2 + 1) * 2 + 1) * 8 + 0) .leaf .leaf))))))
private def witTree28_1 : WitTree := (.node 29239 (((1 * 2 + 0) * 2 + 0) * 8 + 4) (.node 26215 (((3 * 2 + 0) * 2 + 0) * 8 + 2) (.node 23001 (((3 * 2 + 0) * 2 + 0) * 8 + 0) (.node 22221 (((3 * 2 + 0) * 2 + 0) * 8 + 6) (.node 21465 (((5 * 2 + 0) * 2 + 0) * 8 + 4) (.node 21405 (((1 * 2 + 1) * 2 + 1) * 8 + 0) .leaf .leaf) (.node 22119 (((3 * 2 + 0) * 2 + 0) * 8 + 6) .leaf .leaf)) (.node 22899 (((3 * 2 + 0) * 2 + 0) * 8 + 0) (.node 22839 (((3 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 22941 (((3 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf))) (.node 25447 (((1 * 2 + 0) * 2 + 0) * 8 + 5) (.node 23757 (((1 * 2 + 0) * 2 + 0) * 8 + 2) (.node 23655 (((1 * 2 + 0) * 2 + 0) * 8 + 2) .leaf .leaf) (.node 25399 (((3 * 2 + 0) * 2 + 0) * 8 + 5) .leaf .leaf)) (.node 25959 (((3 * 2 + 0) * 2 + 0) * 8 + 2) (.node 25459 (((3 * 2 + 0) * 2 + 0) * 8 + 5) .leaf .leaf) (.node 26061 (((3 * 2 + 0) * 2 + 0) * 8 + 2) .leaf .leaf)))) (.node 27195 (((5 * 2 + 0) * 2 + 0) * 8 + 1) (.node 26467 (((1 * 2 + 0) * 2 + 1) * 8 + 5) (.node 26439 (((7 * 2 + 0) * 2 + 1) * 8 + 2) (.node 26407 (((3 * 2 + 0) * 2 + 1) * 8 + 2) .leaf .leaf) (.node 26445 (((5 * 2 + 0) * 2 + 1) * 8 + 6) .leaf .leaf)) (.node 26471 (((3 * 2 + 0) * 2 + 0) * 8 + 2) (.node 26469 (((3 * 2 + 0) * 2 + 1) * 8 + 2) .leaf .leaf) (.node 26565 (((1 * 2 + 0) * 2 + 1) * 8 + 6) .leaf .leaf))) (.node 28983 (((1 * 2 + 0) * 2 + 0) * 8 + 4) (.node 28203 (((3 * 2 + 0) * 2 + 1) * 8 + 5) (.node 27315 (((1 * 2 + 1) * 2 + 1) * 8 + 5) .leaf .leaf) (.node 28323 (((3 * 2 + 1) * 2 + 0) * 8 + 5) .leaf .leaf)) (.node 29085 (((1 * 2 + 0) * 2 + 0) * 8 + 4) (.node 29043 (((1 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 29145 (((1 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf))))) (.node 29799 (((3 * 2 + 1) * 2 + 1) * 8 + 2) (.node 29495 (((1 * 2 + 0) * 2 + 0) * 8 + 4) (.node 29469 (((3 * 2 + 1) * 2 + 0) * 8 + 0) (.node 29299 (((1 * 2 + 0) * 2 + 0) * 8 + 4) (.node 29287 (((3 * 2 + 0) * 2 + 0) * 8 + 6) .leaf .leaf) (.node 29463 (((1 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf)) (.node 29491 (((1 * 2 + 0) * 2 + 1) * 8 + 4) (.node 29479 (((1 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf) (.node 29493 (((1 * 2 + 1) * 2 + 0) * 8 + 4) .leaf .leaf))) (.node 29553 (((1 * 2 + 0) * 2 + 1) * 8 + 4) (.node 29529 (((3 * 2 + 0) * 2 + 1) * 8 + 0) (.node 29523 (((5 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf) (.node 29539 (((3 * 2 + 0) * 2 + 1) * 8 + 5) .leaf .leaf)) (.node 29589 (((3 * 2 + 0) * 2 + 1) * 8 + 4) (.node 29555 (((1 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 29649 (((7 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf)))) (.node 30405 (((1 * 2 + 0) * 2 + 1) * 8 + 6) (.node 30285 (((1 * 2 + 1) * 2 + 0) * 8 + 2) (.node 30247 (((3 * 2 + 0) * 2 + 1) * 8 + 2) (.node 29901 (((3 * 2 + 1) * 2 + 1) * 8 + 2) .leaf .leaf) (.node 30279 (((3 * 2 + 1) * 2 + 0) * 8 + 6) .leaf .leaf)) (.node 30309 (((3 * 2 + 0) * 2 + 1) * 8 + 2) (.node 30307 (((1 * 2 + 0) * 2 + 1) * 8 + 5) .leaf .leaf) (.node 30311 (((3 * 2 + 0) * 2 + 0) * 8 + 6) .leaf .leaf))) (.node 36301 (((3 * 2 + 0) * 2 + 0) * 8 + 7) (.node 35769 (((1 * 2 + 0) * 2 + 0) * 8 + 7) (.node 35739 (((1 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf) (.node 36253 (((1 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf)) (.node 36507 (((7 * 2 + 0) * 2 + 0) * 8 + 3) (.node 36313 (((1 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf) (.node 36537 (((3 * 2 + 1) * 2 + 1) * 8 + 7) .leaf .leaf))))))
private def witTree28_2 : WitTree := (.node 21363 (((5 * 2 + 0) * 2 + 0) * 8 + 4) witTree28_0 witTree28_1)
private def witTree28_3 : WitTree := (.node 40333 (((1 * 2 + 0) * 2 + 1) * 8 + 7) (.node 39819 (((1 * 2 + 0) * 2 + 1) * 8 + 7) (.node 39323 (((1 * 2 + 0) * 2 + 0) * 8 + 7) (.node 38199 (((3 * 2 + 0) * 2 + 0) * 8 + 4) (.node 37811 (((3 * 2 + 0) * 2 + 0) * 8 + 1) (.node 37787 (((1 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf) (.node 37817 (((1 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf)) (.node 38301 (((3 * 2 + 0) * 2 + 0) * 8 + 4) (.node 38259 (((3 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 38361 (((3 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf))) (.node 39579 (((5 * 2 + 0) * 2 + 0) * 8 + 7) (.node 39353 (((1 * 2 + 0) * 2 + 0) * 8 + 3) (.node 39325 (((3 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 39385 (((3 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf)) (.node 39707 (((3 * 2 + 0) * 2 + 1) * 8 + 0) (.node 39609 (((1 * 2 + 1) * 2 + 1) * 8 + 3) .leaf .leaf) (.node 39737 (((1 * 2 + 0) * 2 + 1) * 8 + 3) .leaf .leaf)))) (.node 40141 (((1 * 2 + 0) * 2 + 0) * 8 + 2) (.node 39849 (((1 * 2 + 1) * 2 + 0) * 8 + 7) (.node 39833 (((1 * 2 + 0) * 2 + 1) * 8 + 7) (.node 39827 (((1 * 2 + 0) * 2 + 1) * 8 + 7) .leaf .leaf) (.node 39835 (((1 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf)) (.node 39865 (((1 * 2 + 0) * 2 + 0) * 8 + 7) (.node 39857 (((3 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf) (.node 40093 (((3 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf))) (.node 40245 (((5 * 2 + 0) * 2 + 1) * 8 + 0) (.node 40215 (((1 * 2 + 0) * 2 + 1) * 8 + 0) (.node 40153 (((3 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 40221 (((7 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf)) (.node 40281 (((3 * 2 + 0) * 2 + 1) * 8 + 0) (.node 40275 (((1 * 2 + 1) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 40305 (((1 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf))))) (.node 45467 (((3 * 2 + 0) * 2 + 0) * 8 + 4) (.node 41907 (((7 * 2 + 0) * 2 + 0) * 8 + 1) (.node 40393 (((3 * 2 + 0) * 2 + 1) * 8 + 0) (.node 40345 (((3 * 2 + 0) * 2 + 1) * 8 + 4) (.node 40341 (((3 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf) (.node 40349 (((3 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf)) (.node 40409 (((3 * 2 + 0) * 2 + 0) * 8 + 4) (.node 40401 (((3 * 2 + 1) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 41787 (((3 * 2 + 1) * 2 + 1) * 8 + 5) .leaf .leaf))) (.node 43449 (((5 * 2 + 0) * 2 + 0) * 8 + 3) (.node 42675 (((5 * 2 + 0) * 2 + 0) * 8 + 5) (.node 42555 (((1 * 2 + 1) * 2 + 1) * 8 + 1) .leaf .leaf) (.node 43419 (((1 * 2 + 1) * 2 + 1) * 8 + 7) .leaf .leaf)) (.node 44217 (((3 * 2 + 0) * 2 + 0) * 8 + 7) (.node 44187 (((3 * 2 + 0) * 2 + 0) * 8 + 7) .leaf .leaf) (.node 45371 (((1 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf)))) (.node 45881 (((3 * 2 + 0) * 2 + 1) * 8 + 5) (.node 45747 (((3 * 2 + 0) * 2 + 0) * 8 + 1) (.node 45497 (((3 * 2 + 0) * 2 + 0) * 8 + 4) (.node 45491 (((1 * 2 + 0) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 45627 (((3 * 2 + 0) * 2 + 0) * 8 + 1) .leaf .leaf)) (.node 45867 (((3 * 2 + 0) * 2 + 1) * 8 + 5) (.node 45851 (((1 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf) (.node 45875 (((3 * 2 + 0) * 2 + 1) * 8 + 1) .leaf .leaf))) (.node 46001 (((1 * 2 + 0) * 2 + 1) * 8 + 4) (.node 45971 (((3 * 2 + 0) * 2 + 1) * 8 + 1) (.node 45883 (((3 * 2 + 0) * 2 + 0) * 8 + 1) .leaf .leaf) (.node 45987 (((7 * 2 + 0) * 2 + 1) * 8 + 1) .leaf .leaf)) (.node 47259 (((1 * 2 + 0) * 2 + 0) * 8 + 3) (.node 46003 (((3 * 2 + 0) * 2 + 0) * 8 + 1) .leaf .leaf) (.node 47289 (((1 * 2 + 0) * 2 + 0) * 8 + 3) .leaf .leaf))))))
private def witTree28_4 : WitTree := (.node 55453 (((1 * 2 + 0) * 2 + 0) * 8 + 3) (.node 52429 (((1 * 2 + 0) * 2 + 0) * 8 + 6) (.node 47545 (((1 * 2 + 0) * 2 + 0) * 8 + 3) (.node 47513 (((1 * 2 + 0) * 2 + 1) * 8 + 3) (.node 47499 (((1 * 2 + 0) * 2 + 1) * 8 + 7) (.node 47417 (((1 * 2 + 0) * 2 + 1) * 8 + 3) .leaf .leaf) (.node 47507 (((1 * 2 + 0) * 2 + 1) * 8 + 7) .leaf .leaf)) (.node 47529 (((5 * 2 + 0) * 2 + 1) * 8 + 3) (.node 47515 (((1 * 2 + 0) * 2 + 0) * 8 + 3) .leaf .leaf) (.node 47537 (((3 * 2 + 0) * 2 + 1) * 8 + 4) .leaf .leaf))) (.node 51661 (((1 * 2 + 0) * 2 + 0) * 8 + 6) (.node 50637 (((1 * 2 + 0) * 2 + 0) * 8 + 6) (.node 50535 (((1 * 2 + 0) * 2 + 0) * 8 + 6) .leaf .leaf) (.node 51613 (((3 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf)) (.node 51867 (((3 * 2 + 0) * 2 + 0) * 8 + 3) (.node 51673 (((3 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 51897 (((3 * 2 + 0) * 2 + 0) * 8 + 3) .leaf .leaf)))) (.node 52875 (((1 * 2 + 0) * 2 + 1) * 8 + 7) (.node 52621 (((3 * 2 + 0) * 2 + 1) * 8 + 7) (.node 52557 (((5 * 2 + 0) * 2 + 1) * 8 + 6) (.node 52551 (((7 * 2 + 0) * 2 + 1) * 8 + 2) .leaf .leaf) (.node 52581 (((3 * 2 + 0) * 2 + 1) * 8 + 2) .leaf .leaf)) (.node 52681 (((1 * 2 + 0) * 2 + 1) * 8 + 6) (.node 52677 (((1 * 2 + 0) * 2 + 1) * 8 + 6) .leaf .leaf) (.node 52685 (((1 * 2 + 0) * 2 + 0) * 8 + 6) .leaf .leaf))) (.node 53661 (((3 * 2 + 1) * 2 + 1) * 8 + 4) (.node 53559 (((3 * 2 + 1) * 2 + 1) * 8 + 4) (.node 52905 (((1 * 2 + 1) * 2 + 0) * 8 + 7) .leaf .leaf) (.node 53619 (((7 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf)) (.node 54375 (((1 * 2 + 1) * 2 + 1) * 8 + 6) (.node 53721 (((7 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf) (.node 54477 (((1 * 2 + 1) * 2 + 1) * 8 + 6) .leaf .leaf))))) (.node 56391 (((3 * 2 + 1) * 2 + 0) * 8 + 6) (.node 55665 (((1 * 2 + 0) * 2 + 1) * 8 + 4) (.node 55581 (((3 * 2 + 1) * 2 + 0) * 8 + 0) (.node 55513 (((1 * 2 + 0) * 2 + 0) * 8 + 3) (.node 55501 (((3 * 2 + 0) * 2 + 0) * 8 + 3) .leaf .leaf) (.node 55575 (((1 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf)) (.node 55635 (((5 * 2 + 0) * 2 + 1) * 8 + 4) (.node 55605 (((1 * 2 + 1) * 2 + 0) * 8 + 4) .leaf .leaf) (.node 55641 (((3 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf))) (.node 55709 (((3 * 2 + 0) * 2 + 0) * 8 + 0) (.node 55701 (((3 * 2 + 0) * 2 + 1) * 8 + 4) (.node 55693 (((1 * 2 + 0) * 2 + 1) * 8 + 7) .leaf .leaf) (.node 55705 (((3 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf)) (.node 55761 (((7 * 2 + 0) * 2 + 1) * 8 + 0) (.node 55753 (((3 * 2 + 0) * 2 + 1) * 8 + 0) .leaf .leaf) (.node 55769 (((3 * 2 + 0) * 2 + 0) * 8 + 0) .leaf .leaf)))) (.node 58035 (((1 * 2 + 0) * 2 + 0) * 8 + 5) (.node 56517 (((1 * 2 + 0) * 2 + 1) * 8 + 6) (.node 56421 (((3 * 2 + 0) * 2 + 1) * 8 + 2) (.node 56397 (((1 * 2 + 1) * 2 + 0) * 8 + 2) .leaf .leaf) (.node 56461 (((3 * 2 + 0) * 2 + 1) * 8 + 7) .leaf .leaf)) (.node 56525 (((1 * 2 + 0) * 2 + 0) * 8 + 2) (.node 56521 (((1 * 2 + 0) * 2 + 1) * 8 + 6) .leaf .leaf) (.node 57915 (((1 * 2 + 0) * 2 + 0) * 8 + 5) .leaf .leaf))) (.node 59577 (((7 * 2 + 0) * 2 + 0) * 8 + 7) (.node 59043 (((7 * 2 + 0) * 2 + 1) * 8 + 1) (.node 58923 (((3 * 2 + 0) * 2 + 1) * 8 + 5) .leaf .leaf) (.node 59547 (((3 * 2 + 1) * 2 + 1) * 8 + 3) .leaf .leaf)) (.node 60585 (((5 * 2 + 0) * 2 + 1) * 8 + 3) (.node 60555 (((1 * 2 + 0) * 2 + 1) * 8 + 7) .leaf .leaf) .leaf)))))
private def witTree28_5 : WitTree := (.node 47387 (((3 * 2 + 0) * 2 + 1) * 8 + 0) witTree28_3 witTree28_4)
private def witTree28_6 : WitTree := (.node 37691 (((3 * 2 + 0) * 2 + 0) * 8 + 1) witTree28_2 witTree28_5)
private def witTree28 : WitTree := witTree28_6

private def applyZ28Aux (u k ta tc m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let b := n / 8
    let c := n % 8
    let nb := (b + k * c + ta) % 2
    let nc := (u * c + tc) % 8
    let acc' := if m.testBit (nb * 8 + nc) then acc + 2 ^ n else acc
    applyZ28Aux u k ta tc m n acc'

private def applyZ28 (u k ta tc m : Nat) : Nat := applyZ28Aux u k ta tc m 16 0

private theorem applyZ28_eq_mask16 (u k ta tc : Nat) (E : Fin 16 → Bool) :
    applyZ28 u k ta tc (mask16 E) =
    mask16 (fun x : Fin 16 =>
      E ⟨((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8, by omega⟩) := by
  have haux : ∀ n (hn : n ≤ 16) (acc : Nat),
      applyZ28Aux u k ta tc (mask16 E) n acc =
      mask16Aux (fun x : Fin 16 =>
        E ⟨((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8, by omega⟩) n hn + acc := by
    intro n
    induction n with
    | zero => intro _ acc; simp [applyZ28Aux, mask16Aux]
    | succ n ih =>
      intro hn acc
      unfold applyZ28Aux mask16Aux
      dsimp only
      rw [mask16_bit E ⟨((n / 8 + k * (n % 8) + ta) % 2) * 8 + (u * (n % 8) + tc) % 8, by omega⟩]
      rw [ih (by omega)]
      cases E ⟨((n / 8 + k * (n % 8) + ta) % 2) * 8 + (u * (n % 8) + tc) % 8, by omega⟩ <;> simp <;> omega
  have h := haux 16 (Nat.le_refl 16) 0
  simpa [applyZ28, mask16] using h

private def checkOrb28 (cnt m : Nat) : Bool :=
  match witLookup witTree28 m with
  | none => false
  | some code =>
    let tc := code % 8
    let q1 := code / 8
    let ta := q1 % 2
    let q2 := q1 / 2
    let k := q2 % 2
    let u := q2 / 2
    (u % 2 == 1) && (u < 8) && orbits28.contains (cnt, applyZ28 u k ta tc m)

private theorem dfsAll_Z2xZ8_orbits : dfsAll byMax28 9 checkOrb28 15 1 1 1 = true := by decide

private def adjZ48At (mE o : Nat) : Nat :=
  (List.range 16).foldl (fun acc e1 =>
    if mE.testBit e1 then
      let b := e1 / 8
      let c := e1 % 8
      [1, 3].foldl (fun acc1 da =>
        (List.range 8).foldl (fun acc2 dc =>
          let e2 := ((b + 1) % 2) * 8 + (c + 2 * dc) % 8
          if mE.testBit e2 then
            let o1 := (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8
            let o2 := (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8
            let acc3 := if o == o1 then acc2 ||| (1 <<< o2) else acc2
            if o == o2 then acc3 ||| (1 <<< o1) else acc3
          else acc2) acc1) acc
    else acc) 0

private def mkAdjZ48 (mE : Nat) : List Nat :=
  (List.range 16).map (adjZ48At mE)

private theorem orb28_0 : dfsNoO byMax28 (mkAdjZ48 5943) 8 16 0 0 0 0 = true := by decide
private theorem orb28_1 : dfsNoO byMax28 (mkAdjZ48 6003) 8 16 0 0 0 0 = true := by decide
private theorem orb28_2 : dfsNoO byMax28 (mkAdjZ48 6045) 8 16 0 0 0 0 = true := by decide
private theorem orb28_3 : dfsNoO byMax28 (mkAdjZ48 6105) 8 16 0 0 0 0 = true := by decide
private theorem orb28_4 : dfsNoO byMax28 (mkAdjZ48 6971) 8 16 0 0 0 0 = true := by decide
private theorem orb28_5 : dfsNoO byMax28 (mkAdjZ48 7091) 8 16 0 0 0 0 = true := by decide
private theorem orb28_6 : dfsNoO byMax28 (mkAdjZ48 10039) 8 16 0 0 0 0 = true := by decide
private theorem orb28_7 : dfsNoO byMax28 (mkAdjZ48 10099) 8 16 0 0 0 0 = true := by decide
private theorem orb28_8 : dfsNoO byMax28 (mkAdjZ48 13111) 8 16 0 0 0 0 = true := by decide
private theorem orb28_9 : dfsNoO byMax28 (mkAdjZ48 14135) 7 16 0 0 0 0 = true := by decide
private theorem orb28_10 : dfsNoO byMax28 (mkAdjZ48 14195) 7 16 0 0 0 0 = true := by decide
private theorem allOrb28_refuted :
    orbits28.all (fun (cnt, mE) => dfsNoO byMax28 (mkAdjZ48 mE) (17 - cnt) 16 0 0 0 0) = true := by
  simp only [orbits28, List.all_cons, List.all_nil, orb28_0, orb28_1, orb28_2, orb28_3, orb28_4, orb28_5, orb28_6, orb28_7, orb28_8, orb28_9, orb28_10, Bool.and_self]

private def encE48 (x : Fin 16) : Fin 32 := ⟨16 * (x.val / 8) + x.val % 8, by omega⟩
private def encO48 (x : Fin 16) : Fin 32 := ⟨16 * (x.val / 8) + 8 + x.val % 8, by omega⟩

private theorem card_z48_even_odd (S : Fin 32 → Bool) :
    subsetCard S =
      subsetCard (fun x : Fin 16 => S (encE48 x)) +
      subsetCard (fun x : Fin 16 => S (encO48 x)) :=
  card_split_32 encE48 encO48
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp [encE48] at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp [encO48] at this; omega))
    (fun x y h => by have := congrArg Fin.val h; simp [encE48, encO48] at this; omega)
    (fun z => by
      by_cases h : (z.val / 8) % 2 = 0
      · exact Or.inl ⟨⟨(z.val / 16) * 8 + z.val % 8, by omega⟩, Fin.ext (by simp [encE48]; omega)⟩
      · exact Or.inr ⟨⟨(z.val / 16) * 8 + z.val % 8, by omega⟩, Fin.ext (by simp [encO48]; omega)⟩)
    S

private theorem z48_mul_val (x y : Fin 32) :
    (Z4xZ8.mul x y).val = ((x.val / 8 + y.val / 8) % 4) * 8 + (x.val % 8 + y.val % 8) % 8 := rfl

private theorem z28_mul_val (x y : Fin 16) :
    (Z2xZ8.mul x y).val = ((x.val / 8 + y.val / 8) % 2) * 8 + (x.val % 8 + y.val % 8) % 8 := rfl

private theorem z48_coset_ap4Free (S : Fin 32 → Bool) (hfree : Z4xZ8.AP4Free S)
    (r : Nat) (hr : r < 2) :
    Z2xZ8.AP4Free (fun x : Fin 16 => S ⟨16 * (x.val / 8) + 8 * r + x.val % 8, by omega⟩) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  let enc : Fin 16 → Fin 32 := fun x => ⟨16 * (x.val / 8) + 8 * r + x.val % 8, by omega⟩
  let a' : Fin 32 := enc a
  let g' : Fin 32 := ⟨16 * (g.val / 8) + g.val % 8, by omega⟩
  have hstep : ∀ x : Fin 16, Z4xZ8.mul (enc x) g' = enc (Z2xZ8.mul x g) := by
    intro x
    apply Fin.ext
    rw [z48_mul_val]
    dsimp only [enc, g']
    rw [z28_mul_val]
    have hx := x.isLt; have hg := g.isLt
    omega
  have ht1 := hstep a
  have ht2 : Z4xZ8.mul (Z4xZ8.mul a' g') g' = enc (Z2xZ8.mul (Z2xZ8.mul a g) g) := by
    rw [ht1]; exact hstep _
  have ht3 : Z4xZ8.mul (Z4xZ8.mul (Z4xZ8.mul a' g') g') g' =
      enc (Z2xZ8.mul (Z2xZ8.mul (Z2xZ8.mul a g) g) g) := by
    rw [ht2]; exact hstep _
  have hinj : ∀ x y : Fin 16, enc x = enc y → x = y := by
    intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp [enc] at this; omega
  apply hfree
  refine ⟨a', g', m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1]; exact m1
  · rw [ht2]; exact m2
  · rw [ht3]; exact m3
  · rw [ht1]; intro h; exact d01 (hinj _ _ h)
  · rw [ht2]; intro h; exact d02 (hinj _ _ h)
  · rw [ht3]; intro h; exact d03 (hinj _ _ h)
  · intro h; exact d12 (hinj _ _ (ht1.symm.trans (h.trans ht2)))
  · intro h; exact d13 (hinj _ _ (ht1.symm.trans (h.trans ht3)))
  · intro h; exact d23 (hinj _ _ (ht2.symm.trans (h.trans ht3)))

private theorem odd_sq_mod8 (u : Nat) (hodd : u % 2 = 1) (hlt : u < 8) :
    (u * u) % 8 = 1 := by
  have : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem mod4_cancel_even (a t sa : Nat) (ha : a < 4) (ht : t % 2 = 0) :
    ((a + t + sa) % 4 + t + (4 - sa % 4)) % 4 = a := by omega

private theorem mod4_cancel_even' (a t sa : Nat) (ha : a < 4) (ht : t % 2 = 0) :
    ((a + t + (4 - sa % 4)) % 4 + t + sa) % 4 = a := by omega

private theorem two_mul_even (k v : Nat) : (2 * k * v) % 2 = 0 := by
  rw [Nat.mul_assoc]; omega

private theorem z48_affine_equiv (u k sa tc : Nat) (hodd : u % 2 = 1) (hlt : u < 8)
    (S : Fin 32 → Bool) (hfree : Z4xZ8.AP4Free S) :
    Z4xZ8.AP4Free (fun z : Fin 32 =>
      S ⟨((z.val / 8 + 2 * k * (z.val % 8) + sa) % 4) * 8 + (u * (z.val % 8) + tc) % 8, by omega⟩) ∧
    subsetCard (fun z : Fin 32 =>
      S ⟨((z.val / 8 + 2 * k * (z.val % 8) + sa) % 4) * 8 + (u * (z.val % 8) + tc) % 8, by omega⟩) =
    subsetCard S := by
  let f : Fin 32 → Fin 32 := fun z =>
    ⟨((z.val / 8 + 2 * k * (z.val % 8) + sa) % 4) * 8 + (u * (z.val % 8) + tc) % 8, by omega⟩
  let fInv : Fin 32 → Fin 32 := fun w =>
    let c := (u * (w.val % 8 + 8 - tc % 8)) % 8
    ⟨((w.val / 8 + 2 * k * c + (4 - sa % 4)) % 4) * 8 + c, by omega⟩
  have hu : (u * u) % 8 = 1 := odd_sq_mod8 u hodd hlt
  have hleft : ∀ z : Fin 32, fInv (f z) = z := by
    intro z
    apply Fin.ext
    dsimp only [f, fInv]
    have hc : (u * (((u * (z.val % 8) + tc) % 8) + 8 - tc % 8)) % 8 = z.val % 8 := by
      have h1 : ((u * (z.val % 8) + tc) % 8 + 8 - tc % 8) % 8 = (u * (z.val % 8)) % 8 := by omega
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hu]
      have : z.val % 8 < 8 := Nat.mod_lt _ (by decide)
      simp [Nat.mod_eq_of_lt this]
    have hmod8 : (((z.val / 8 + 2 * k * (z.val % 8) + sa) % 4) * 8 + (u * (z.val % 8) + tc) % 8) % 8 =
        (u * (z.val % 8) + tc) % 8 := by omega
    have hdiv8 : (((z.val / 8 + 2 * k * (z.val % 8) + sa) % 4) * 8 + (u * (z.val % 8) + tc) % 8) / 8 =
        (z.val / 8 + 2 * k * (z.val % 8) + sa) % 4 := by omega
    rw [hmod8, hdiv8, hc]
    have hz : z.val / 8 < 4 := by have := z.isLt; omega
    rw [mod4_cancel_even (z.val / 8) (2 * k * (z.val % 8)) sa hz (two_mul_even k (z.val % 8))]
    omega
  have hright : ∀ w : Fin 32, f (fInv w) = w := by
    intro w
    apply Fin.ext
    dsimp only [f, fInv]
    let c := (u * (w.val % 8 + 8 - tc % 8)) % 8
    have hdiv8 : (((w.val / 8 + 2 * k * c + (4 - sa % 4)) % 4) * 8 + c) / 8 =
        (w.val / 8 + 2 * k * c + (4 - sa % 4)) % 4 := by
      have : c < 8 := Nat.mod_lt _ (by decide); omega
    have hmod8 : (((w.val / 8 + 2 * k * c + (4 - sa % 4)) % 4) * 8 + c) % 8 = c := by
      have : c < 8 := Nat.mod_lt _ (by decide); omega
    rw [hdiv8, hmod8]
    have hc2 : (u * c + tc) % 8 = w.val % 8 := by
      dsimp only [c]
      have h1 : (u * ((u * (w.val % 8 + 8 - tc % 8)) % 8)) % 8 = (w.val % 8 + 8 - tc % 8) % 8 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hu]; simp
      rw [Nat.add_mod, h1]; omega
    rw [hc2]
    have hw : w.val / 8 < 4 := by have := w.isLt; omega
    rw [mod4_cancel_even' (w.val / 8) (2 * k * c) sa hw (two_mul_even k c)]
    omega
  have hpres : ∀ a g : Fin 32, ∃ g' : Fin 32,
      f (Z4xZ8.mul a g) = Z4xZ8.mul (f a) g' ∧
      f (Z4xZ8.mul (Z4xZ8.mul a g) g) = Z4xZ8.mul (Z4xZ8.mul (f a) g') g' ∧
      f (Z4xZ8.mul (Z4xZ8.mul (Z4xZ8.mul a g) g) g) = Z4xZ8.mul (Z4xZ8.mul (Z4xZ8.mul (f a) g') g') g' := by
    intro a g
    let g' : Fin 32 := ⟨((g.val / 8 + 2 * k * (g.val % 8)) % 4) * 8 + (u * (g.val % 8)) % 8, by omega⟩
    have hstep : ∀ x : Fin 32, f (Z4xZ8.mul x g) = Z4xZ8.mul (f x) g' := by
      intro x
      apply Fin.ext
      rw [z48_mul_val]
      dsimp only [f, g']
      rw [z48_mul_val]
      have h2k_mod : (2 * k * ((x.val % 8 + g.val % 8) % 8)) % 4 =
          (2 * k * (x.val % 8) + 2 * k * (g.val % 8)) % 4 := by
        have hq : x.val % 8 + g.val % 8 = 8 * ((x.val % 8 + g.val % 8) / 8) + (x.val % 8 + g.val % 8) % 8 :=
          (Nat.div_add_mod (x.val % 8 + g.val % 8) 8).symm
        have h1 : 2 * k * (x.val % 8 + g.val % 8) = 2 * k * (x.val % 8) + 2 * k * (g.val % 8) :=
          Nat.mul_add (2 * k) _ _
        have h2 : 2 * k * (x.val % 8 + g.val % 8) =
            4 * (4 * k * ((x.val % 8 + g.val % 8) / 8)) + 2 * k * ((x.val % 8 + g.val % 8) % 8) := by
          conv => lhs; rw [hq, Nat.mul_add]
          have hmul8 : 2 * k * (8 * ((x.val % 8 + g.val % 8) / 8)) =
              4 * (4 * k * ((x.val % 8 + g.val % 8) / 8)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 * k) 8]
            have : 8 * (2 * k) = 4 * (4 * k) := by omega
            rw [this, Nat.mul_assoc]
          rw [hmul8]
        rw [← h1, h2, Nat.mul_add_mod]
      have hu_mod : (u * ((x.val % 8 + g.val % 8) % 8)) % 8 =
          (u * (x.val % 8) + u * (g.val % 8)) % 8 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      have hdivL : (((x.val / 8 + g.val / 8) % 4) * 8 + (x.val % 8 + g.val % 8) % 8) / 8 =
          (x.val / 8 + g.val / 8) % 4 := by omega
      have hmodL : (((x.val / 8 + g.val / 8) % 4) * 8 + (x.val % 8 + g.val % 8) % 8) % 8 =
          (x.val % 8 + g.val % 8) % 8 := by omega
      have hdivR1 : (((x.val / 8 + 2 * k * (x.val % 8) + sa) % 4) * 8 + (u * (x.val % 8) + tc) % 8) / 8 =
          (x.val / 8 + 2 * k * (x.val % 8) + sa) % 4 := by omega
      have hmodR1 : (((x.val / 8 + 2 * k * (x.val % 8) + sa) % 4) * 8 + (u * (x.val % 8) + tc) % 8) % 8 =
          (u * (x.val % 8) + tc) % 8 := by omega
      have hdivR2 : (((g.val / 8 + 2 * k * (g.val % 8)) % 4) * 8 + (u * (g.val % 8)) % 8) / 8 =
          (g.val / 8 + 2 * k * (g.val % 8)) % 4 := by omega
      have hmodR2 : (((g.val / 8 + 2 * k * (g.val % 8)) % 4) * 8 + (u * (g.val % 8)) % 8) % 8 =
          (u * (g.val % 8)) % 8 := by omega
      rw [hdivL, hmodL, hdivR1, hmodR1, hdivR2, hmodR2]
      have hpart1 : ((x.val / 8 + g.val / 8) % 4 + 2 * k * ((x.val % 8 + g.val % 8) % 8) + sa) % 4 =
          ((x.val / 8 + 2 * k * (x.val % 8) + sa) % 4 + (g.val / 8 + 2 * k * (g.val % 8)) % 4) % 4 := by
        omega
      have hpart2 : (u * ((x.val % 8 + g.val % 8) % 8) + tc) % 8 =
          ((u * (x.val % 8) + tc) % 8 + (u * (g.val % 8)) % 8) % 8 := by
        rw [Nat.add_mod, hu_mod]; omega
      rw [hpart1, hpart2]
    refine ⟨g', hstep a, ?_, ?_⟩
    · rw [hstep, hstep]
    · rw [hstep, hstep, hstep]
  exact ap4Free_comp_equiv Z4xZ8 f fInv hleft hright hpres hfree

private theorem adjZ48At_sound (E O : Fin 16 → Bool) (S : Fin 32 → Bool)
    (hE : ∀ x : Fin 16, E x = S (encE48 x))
    (hO : ∀ x : Fin 16, O x = S (encO48 x))
    (hfree : Z4xZ8.AP4Free S)
    (p : Nat) (hp : p < 16) (q : Fin 16)
    (hOp : O ⟨p, hp⟩ = true)
    (hbit : (adjZ48At (mask16 E) p).testBit q.val = true) : O q = false := by
  have hinner : ∀ (b c da : Nat) (l : List Nat) (init : Nat),
      (l.foldl (fun acc2 dc =>
        let e2 := ((b + 1) % 2) * 8 + (c + 2 * dc) % 8
        if (mask16 E).testBit e2 then
          let o1 := (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8
          let o2 := (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8
          let acc3 := if p == o1 then acc2 ||| (1 <<< o2) else acc2
          if p == o2 then acc3 ||| (1 <<< o1) else acc3
        else acc2) init).testBit q.val = true →
      init.testBit q.val = true ∨
      ∃ dc ∈ l,
        (mask16 E).testBit (((b + 1) % 2) * 8 + (c + 2 * dc) % 8) = true ∧
        ((p = (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8 ∧
          q.val = (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8) ∨
         (p = (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8 ∧
          q.val = (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8)) := by
    intro b c da l
    induction l with
    | nil => intro init h; exact Or.inl h
    | cons dc dcs ih =>
      intro init h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨dc', hdc', hm, hp'⟩
      · split at h1
        · rename_i hm
          split at h1
          · rename_i hpo2
            rw [Nat.testBit_or, Bool.or_eq_true] at h1
            rcases h1 with h1 | h1
            · split at h1
              · rename_i hpo1
                rw [Nat.testBit_or, Bool.or_eq_true] at h1
                rcases h1 with h1 | h1
                · exact Or.inl h1
                · exact Or.inr ⟨dc, List.mem_cons_self, hm, Or.inl ⟨beq_iff_eq.mp hpo1, testBit_one_shl_eq h1⟩⟩
              · exact Or.inl h1
            · exact Or.inr ⟨dc, List.mem_cons_self, hm, Or.inr ⟨beq_iff_eq.mp hpo2, testBit_one_shl_eq h1⟩⟩
          · split at h1
            · rename_i hpo1
              rw [Nat.testBit_or, Bool.or_eq_true] at h1
              rcases h1 with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨dc, List.mem_cons_self, hm, Or.inl ⟨beq_iff_eq.mp hpo1, testBit_one_shl_eq h1⟩⟩
            · exact Or.inl h1
        · exact Or.inl h1
      · exact Or.inr ⟨dc', List.mem_cons_of_mem _ hdc', hm, hp'⟩
  have hmid : ∀ (b c : Nat) (das : List Nat) (init : Nat),
      (das.foldl (fun acc1 da =>
        (List.range 8).foldl (fun acc2 dc =>
          let e2 := ((b + 1) % 2) * 8 + (c + 2 * dc) % 8
          if (mask16 E).testBit e2 then
            let o1 := (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8
            let o2 := (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8
            let acc3 := if p == o1 then acc2 ||| (1 <<< o2) else acc2
            if p == o2 then acc3 ||| (1 <<< o1) else acc3
          else acc2) acc1) init).testBit q.val = true →
      init.testBit q.val = true ∨
      ∃ da ∈ das, ∃ dc ∈ List.range 8,
        (mask16 E).testBit (((b + 1) % 2) * 8 + (c + 2 * dc) % 8) = true ∧
        ((p = (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8 ∧
          q.val = (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8) ∨
         (p = (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8 ∧
          q.val = (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8)) := by
    intro b c das
    induction das with
    | nil => intro init h; exact Or.inl h
    | cons da ds ih =>
      intro init h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨da', hda', dc', hdc', hm, hp'⟩
      · rcases hinner b c da (List.range 8) init h1 with h2 | ⟨dc, hdc, hm, hpair⟩
        · exact Or.inl h2
        · exact Or.inr ⟨da, List.mem_cons_self, dc, hdc, hm, hpair⟩
      · exact Or.inr ⟨da', List.mem_cons_of_mem _ hda', dc', hdc', hm, hp'⟩
  have houter : ∀ (l : List Nat) (init : Nat),
      (l.foldl (fun acc e1 =>
        if (mask16 E).testBit e1 then
          let b := e1 / 8
          let c := e1 % 8
          [1, 3].foldl (fun acc1 da =>
            (List.range 8).foldl (fun acc2 dc =>
              let e2 := ((b + 1) % 2) * 8 + (c + 2 * dc) % 8
              if (mask16 E).testBit e2 then
                let o1 := (((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8
                let o2 := (((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8
                let acc3 := if p == o1 then acc2 ||| (1 <<< o2) else acc2
                if p == o2 then acc3 ||| (1 <<< o1) else acc3
              else acc2) acc1) acc
        else acc) init).testBit q.val = true →
      init.testBit q.val = true ∨
      ∃ e1 ∈ l, ∃ da ∈ [1, 3], ∃ dc ∈ List.range 8,
        (mask16 E).testBit e1 = true ∧
        (mask16 E).testBit (((e1 / 8 + 1) % 2) * 8 + (e1 % 8 + 2 * dc) % 8) = true ∧
        ((p = (((2 * (e1 / 8) + da) % 4) / 2) * 8 + (e1 % 8 + dc) % 8 ∧
          q.val = (((2 * (e1 / 8) + 3 * da) % 4) / 2) * 8 + (e1 % 8 + 3 * dc) % 8) ∨
         (p = (((2 * (e1 / 8) + 3 * da) % 4) / 2) * 8 + (e1 % 8 + 3 * dc) % 8 ∧
          q.val = (((2 * (e1 / 8) + da) % 4) / 2) * 8 + (e1 % 8 + dc) % 8)) := by
    intro l
    induction l with
    | nil => intro init h; exact Or.inl h
    | cons e1 es ih =>
      intro init h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨e1', he1', da', hda', dc', hdc', hm1, hm2, hp'⟩
      · split at h1
        · rename_i hm1
          rcases hmid (e1 / 8) (e1 % 8) [1, 3] init h1 with h2 | ⟨da, hda, dc, hdc, hm2, hpair⟩
          · exact Or.inl h2
          · exact Or.inr ⟨e1, List.mem_cons_self, da, hda, dc, hdc, hm1, hm2, hpair⟩
        · exact Or.inl h1
      · exact Or.inr ⟨e1', List.mem_cons_of_mem _ he1', da', hda', dc', hdc', hm1, hm2, hp'⟩
  rcases houter (List.range 16) 0 hbit with h0 | ⟨e1, he1, da, hda, dc, hdc, hm1, hm2, hpair⟩
  · simp at h0
  · have he1lt : e1 < 16 := List.mem_range.mp he1
    have hdclt : dc < 8 := List.mem_range.mp hdc
    have hda_val : da = 1 ∨ da = 3 := by simpa using hda
    cases hOq : O q
    · rfl
    · exfalso
      let b := e1 / 8
      let c := e1 % 8
      have hb_lt : b < 2 := by dsimp only [b]; omega
      have hc_lt : c < 8 := by dsimp only [c]; omega
      have hEe1 : E ⟨e1, he1lt⟩ = true := by rw [← mask16_bit E ⟨e1, he1lt⟩]; exact hm1
      have hEe2 : E ⟨((b + 1) % 2) * 8 + (c + 2 * dc) % 8, by omega⟩ = true := by
        rw [← mask16_bit E ⟨((b + 1) % 2) * 8 + (c + 2 * dc) % 8, by omega⟩]; exact hm2
      have hOo1 : O ⟨(((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8, by omega⟩ = true := by
        rcases hpair with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
        · have : (⟨(((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8, by omega⟩ : Fin 16) = ⟨p, hp⟩ :=
            Fin.ext hp1.symm
          rw [this]; exact hOp
        · have : (⟨(((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8, by omega⟩ : Fin 16) = q :=
            Fin.ext hq1.symm
          rw [this]; exact hOq
      have hOo2 : O ⟨(((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8, by omega⟩ = true := by
        rcases hpair with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
        · have : (⟨(((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8, by omega⟩ : Fin 16) = q :=
            Fin.ext hq2.symm
          rw [this]; exact hOq
        · have : (⟨(((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8, by omega⟩ : Fin 16) = ⟨p, hp⟩ :=
            Fin.ext hp2.symm
          rw [this]; exact hOp
      let t0 : Fin 32 := encE48 ⟨e1, he1lt⟩
      let g : Fin 32 := ⟨da * 8 + dc, by omega⟩
      have ht1 : Z4xZ8.mul t0 g = encO48 ⟨(((2 * b + da) % 4) / 2) * 8 + (c + dc) % 8, by omega⟩ := by
        apply Fin.ext; rw [z48_mul_val]; dsimp only [t0, g, encE48, encO48]
        have hb0 : b = 0 ∨ b = 1 := by omega
        rcases hda_val with rfl | rfl <;> rcases hb0 with hb0 | hb0 <;> simp [b, c] at hb0 ⊢ <;> omega
      have ht2 : Z4xZ8.mul (Z4xZ8.mul t0 g) g = encE48 ⟨((b + 1) % 2) * 8 + (c + 2 * dc) % 8, by omega⟩ := by
        rw [ht1]; apply Fin.ext; rw [z48_mul_val]; dsimp only [g, encE48, encO48]
        have hb0 : b = 0 ∨ b = 1 := by omega
        rcases hda_val with rfl | rfl <;> rcases hb0 with hb0 | hb0 <;> simp [b, c] at hb0 ⊢ <;> omega
      have ht3 : Z4xZ8.mul (Z4xZ8.mul (Z4xZ8.mul t0 g) g) g =
          encO48 ⟨(((2 * b + 3 * da) % 4) / 2) * 8 + (c + 3 * dc) % 8, by omega⟩ := by
        rw [ht2]; apply Fin.ext; rw [z48_mul_val]; dsimp only [g, encE48, encO48]
        have hb0 : b = 0 ∨ b = 1 := by omega
        rcases hda_val with rfl | rfl <;> rcases hb0 with hb0 | hb0 <;> simp [b, c] at hb0 ⊢ <;> omega
      apply hfree
      refine ⟨t0, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hE ⟨e1, he1lt⟩]; exact hEe1
      · rw [ht1, ← hO _]; exact hOo1
      · rw [ht2, ← hE _]; exact hEe2
      · rw [ht3, ← hO _]; exact hOo2
      · intro h; rw [ht1] at h; have := congrArg Fin.val h; simp [t0, encE48, encO48, b, c] at this; omega
      · intro h; rw [ht2] at h; have := congrArg Fin.val h; simp [t0, encE48, b, c] at this; omega
      · intro h; rw [ht3] at h; have := congrArg Fin.val h; simp [t0, encE48, encO48, b, c] at this; omega
      · intro h; rw [ht2, ht1] at h; have := congrArg Fin.val h; simp [encE48, encO48, b, c] at this; omega
      · intro h; rw [ht3, ht1] at h; have := congrArg Fin.val h; simp [encO48, b, c] at this; rcases hda_val with rfl | rfl <;> omega
      · intro h; rw [ht3, ht2] at h; have := congrArg Fin.val h; simp [encE48, encO48, b, c] at this; omega

/-- **Unconditional Kernel Upper Bound**: `alpha4(Z_4 × Z_8) ≤ 16`. -/
theorem upper_Z4xZ8_16 : Z4xZ8.UpperBound 16 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 16
  · exact hle
  · exfalso
    have hcardS : 17 ≤ subsetCard S := by omega
    have hex1 : ∃ S1 : Fin 32 → Bool, Z4xZ8.AP4Free S1 ∧ 17 ≤ subsetCard S1 ∧
        9 ≤ subsetCard (fun x : Fin 16 => S1 (encE48 x)) := by
      have hsp := card_z48_even_odd S
      by_cases hE : 9 ≤ subsetCard (fun x : Fin 16 => S (encE48 x))
      · exact ⟨S, hfree, hcardS, hE⟩
      · have hO : 9 ≤ subsetCard (fun x : Fin 16 => S (encO48 x)) := by omega
        have haff := z48_affine_equiv 1 0 1 0 (by decide) (by decide) S hfree
        refine ⟨fun z => S ⟨((z.val / 8 + 2 * 0 * (z.val % 8) + 1) % 4) * 8 + (1 * (z.val % 8) + 0) % 8, by omega⟩,
          haff.1, by rw [haff.2]; exact hcardS, ?_⟩
        have heq : (fun x : Fin 16 =>
            S ⟨(((encE48 x).val / 8 + 2 * 0 * ((encE48 x).val % 8) + 1) % 4) * 8 +
               (1 * ((encE48 x).val % 8) + 0) % 8, by omega⟩) =
            (fun x : Fin 16 => S (encO48 x)) := by
          funext x; congr 1; apply Fin.ext; simp [encE48, encO48]; omega
        rw [heq]; exact hO
    obtain ⟨S1, hfree1, hcard1, hE1card⟩ := hex1
    obtain ⟨x0, hx0⟩ := exists_true_of_card_pos (show 0 < subsetCard (fun x : Fin 16 => S1 (encE48 x)) by omega)
    let b0 := x0.val / 8
    let c0 := x0.val % 8
    have haff2 := z48_affine_equiv 1 0 (2 * b0) c0 (by decide) (by decide) S1 hfree1
    let S2 : Fin 32 → Bool := fun z =>
      S1 ⟨((z.val / 8 + 2 * 0 * (z.val % 8) + 2 * b0) % 4) * 8 + (1 * (z.val % 8) + c0) % 8, by omega⟩
    have hfree2 : Z4xZ8.AP4Free S2 := haff2.1
    have hcard2 : 17 ≤ subsetCard S2 := by rw [haff2.2]; exact hcard1
    let E2 : Fin 16 → Bool := fun x => S2 (encE48 x)
    have hE2_0 : E2 ⟨0, by decide⟩ = true := by
      dsimp only [E2, S2]
      have heq : (⟨(((encE48 ⟨0, by decide⟩).val / 8 + 2 * 0 * ((encE48 ⟨0, by decide⟩).val % 8) + 2 * b0) % 4) * 8 +
          (1 * ((encE48 ⟨0, by decide⟩).val % 8) + c0) % 8, by omega⟩ : Fin 32) = encE48 x0 := by
        apply Fin.ext; simp [encE48, b0, c0]; omega
      rw [heq]; exact hx0
    have hE2card : 9 ≤ subsetCard E2 := by
      let E1 : Fin 16 → Bool := fun y => S1 (encE48 y)
      have hfn : E2 = fun x : Fin 16 =>
          E1 ⟨((x.val / 8 + b0) % 2) * 8 + (x.val % 8 + c0) % 8, by omega⟩ := by
        funext x; dsimp only [E2, E1, S2]; congr 1; apply Fin.ext; simp [encE48, b0, c0]; omega
      have hbij : subsetCard E2 = subsetCard E1 := by
        rw [hfn]
        exact subsetCard_comp_bij
          (fun x : Fin 16 => ⟨((x.val / 8 + b0) % 2) * 8 + (x.val % 8 + c0) % 8, by omega⟩)
          (fun y : Fin 16 => ⟨((y.val / 8 + b0) % 2) * 8 + (y.val % 8 + 8 - c0) % 8, by omega⟩)
          (fun x => Fin.ext (by simp [b0, c0]; omega))
          (fun y => Fin.ext (by simp [b0, c0]; omega)) E1
      rw [hbij]; exact hE1card
    have hE2free : Z2xZ8.AP4Free E2 := by
      have h := z48_coset_ap4Free S2 hfree2 0 (by decide)
      have heq : (fun x : Fin 16 => S2 ⟨16 * (x.val / 8) + 8 * 0 + x.val % 8, by omega⟩) = E2 := rfl
      rw [heq] at h; exact h
    have hchkE2 : checkOrb28 (subsetCard E2) (mask16 E2) = true :=
      dfsAll_from1_sound byMax28 9 checkOrb28 E2 hE2_0
        (byMax_legal_of_ap4Free Z2xZ8 byMax28 byMax28_valid E2 hE2free)
        hE2card dfsAll_Z2xZ8_orbits
    unfold checkOrb28 at hchkE2
    cases hlu : witLookup witTree28 (mask16 E2) with
    | none => rw [hlu] at hchkE2; cases hchkE2
    | some code =>
      rw [hlu] at hchkE2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkE2
      obtain ⟨⟨hodd, hlt8⟩, hmemOrb⟩ := hchkE2
      let tc := code % 8
      let q1 := code / 8
      let ta := q1 % 2
      let q2 := q1 / 2
      let k := q2 % 2
      let u := q2 / 2
      have haff3 := z48_affine_equiv u k (2 * ta) tc hodd hlt8 S2 hfree2
      let S3 : Fin 32 → Bool := fun z =>
        S2 ⟨((z.val / 8 + 2 * k * (z.val % 8) + 2 * ta) % 4) * 8 + (u * (z.val % 8) + tc) % 8, by omega⟩
      have hfree3 : Z4xZ8.AP4Free S3 := haff3.1
      have hcard3 : 17 ≤ subsetCard S3 := by rw [haff3.2]; exact hcard2
      let E3 : Fin 16 → Bool := fun x => S3 (encE48 x)
      let O3 : Fin 16 → Bool := fun x => S3 (encO48 x)
      have hE3fn : E3 = fun x : Fin 16 =>
          E2 ⟨((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8, by omega⟩ := by
        funext x; dsimp only [E3, E2, S3]; congr 1; apply Fin.ext
        dsimp only [encE48]
        have hdiv : (16 * (x.val / 8) + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
        have hmod : (16 * (x.val / 8) + x.val % 8) % 8 = x.val % 8 := by omega
        have hdivR : (((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8) / 8 =
            (x.val / 8 + k * (x.val % 8) + ta) % 2 := by omega
        have hmodR : (((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8) % 8 =
            (u * (x.val % 8) + tc) % 8 := by omega
        rw [hdiv, hmod, hdivR, hmodR]
        have hfac : 2 * (x.val / 8) + 2 * k * (x.val % 8) + 2 * ta =
            2 * (x.val / 8 + k * (x.val % 8) + ta) := by
          rw [Nat.mul_assoc 2 k, ← Nat.mul_add, ← Nat.mul_add]
        rw [hfac]; omega
      have hE3mask : mask16 E3 = applyZ28 u k ta tc (mask16 E2) := by
        rw [hE3fn, applyZ28_eq_mask16]
      have hE3card : subsetCard E3 = subsetCard E2 := by
        rw [hE3fn]
        have hu8 : (u * u) % 8 = 1 := odd_sq_mod8 u hodd hlt8
        exact subsetCard_comp_bij
          (fun x : Fin 16 => ⟨((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8, by omega⟩)
          (fun y : Fin 16 =>
            let c := (u * (y.val % 8 + 8 - tc % 8)) % 8
            ⟨((y.val / 8 + k * c + ta) % 2) * 8 + c, by omega⟩)
          (fun x => Fin.ext (by
            dsimp only
            have hc : (u * (((u * (x.val % 8) + tc) % 8) + 8 - tc % 8)) % 8 = x.val % 8 := by
              have h1 : ((u * (x.val % 8) + tc) % 8 + 8 - tc % 8) % 8 = (u * (x.val % 8)) % 8 := by omega
              rw [Nat.mul_mod, h1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hu8]
              have : x.val % 8 < 8 := Nat.mod_lt _ (by decide)
              simp [Nat.mod_eq_of_lt this]
            have hmod8 : (((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8) % 8 =
                (u * (x.val % 8) + tc) % 8 := by omega
            have hdiv8 : (((x.val / 8 + k * (x.val % 8) + ta) % 2) * 8 + (u * (x.val % 8) + tc) % 8) / 8 =
                (x.val / 8 + k * (x.val % 8) + ta) % 2 := by omega
            rw [hmod8, hdiv8, hc]
            have hx := x.isLt; omega))
          (fun y => Fin.ext (by
            dsimp only
            let c := (u * (y.val % 8 + 8 - tc % 8)) % 8
            have hc2 : (u * c + tc) % 8 = y.val % 8 := by
              dsimp only [c]
              have h1 : (u * ((u * (y.val % 8 + 8 - tc % 8)) % 8)) % 8 = (y.val % 8 + 8 - tc % 8) % 8 := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hu8]; simp
              rw [Nat.add_mod, h1]; omega
            have hdiv8 : (((y.val / 8 + k * c + ta) % 2) * 8 + c) / 8 = (y.val / 8 + k * c + ta) % 2 := by
              have : c < 8 := Nat.mod_lt _ (by decide); omega
            have hmod8 : (((y.val / 8 + k * c + ta) % 2) * 8 + c) % 8 = c := by
              have : c < 8 := Nat.mod_lt _ (by decide); omega
            rw [hdiv8, hmod8, hc2]
            have hy := y.isLt; omega)) E2
      have hinOrb : (subsetCard E3, mask16 E3) ∈ orbits28 := by
        rw [hE3card, hE3mask]
        exact List.contains_iff_mem.mp hmemOrb
      have href : dfsNoO byMax28 (mkAdjZ48 (mask16 E3)) (17 - subsetCard E3) 16 0 0 0 0 = true :=
        List.all_eq_true.mp allOrb28_refuted (subsetCard E3, mask16 E3) hinOrb
      have hO3free : Z2xZ8.AP4Free O3 := by
        have h := z48_coset_ap4Free S3 hfree3 1 (by decide)
        have heq : (fun x : Fin 16 => S3 ⟨16 * (x.val / 8) + 8 * 1 + x.val % 8, by omega⟩) = O3 := rfl
        rw [heq] at h; exact h
      have hO3card : 17 - subsetCard E3 ≤ subsetCard O3 := by
        have hsp := card_z48_even_odd S3
        dsimp only [E3, O3]; omega
      have hO3adj : ∀ (p : Nat) (hp : p < 16) (q : Fin 16),
          O3 ⟨p, hp⟩ = true → ((mkAdjZ48 (mask16 E3)).getD p 0).testBit q.val = true → O3 q = false := by
        intro p hp q hOp hbit
        have hget : (mkAdjZ48 (mask16 E3)).getD p 0 = adjZ48At (mask16 E3) p := by
          unfold mkAdjZ48
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
          rfl
        rw [hget] at hbit
        exact adjZ48At_sound E3 O3 S3 (fun _ => rfl) (fun _ => rfl) hfree3 p hp q hOp hbit
      exact dfsNoO_sound byMax28 (mkAdjZ48 (mask16 E3)) (17 - subsetCard E3) O3
        (byMax_legal_of_ap4Free Z2xZ8 byMax28 byMax28_valid O3 hO3free)
        hO3adj hO3card href

/-- **Exact maximum**: `alpha4(Z_4 × Z_8) = 16`. -/
theorem exact_Z4xZ8 : Z4xZ8.ExactMax 16 :=
  ⟨lowerBound_of_mask Z4xZ8 0xecec44a9 (by decide) (by decide), upper_Z4xZ8_16⟩

/-- **Exact maximum (Order-64 Group #7/11)**: `alpha4(Z_2 × Z_4 × Z_8) = 32`. -/
theorem exact_Z2xZ4xZ8 : Z2xZ4xZ8.ExactMax 32 :=
  exact_Z2xZ4xZ8_of_Z4xZ8 upper_Z4xZ8_16

/-- **Combined Kernel Summary (7 of 11 order-64 abelian groups exact + `Z_64 ≤ 26`)**. -/
theorem seven_of_eleven_order64 :
    Z2_6.ExactMax 64 ∧
    Z2_4xZ4.ExactMax 48 ∧
    Z2_3xZ8.ExactMax 40 ∧
    Z2_2xZ4_2.ExactMax 40 ∧
    Z2_2xZ16.ExactMax 32 ∧
    Z2xZ32.ExactMax 26 ∧
    Z2xZ4xZ8.ExactMax 32 ∧
    Z64.UpperBound 26 :=
  ⟨exact_Z2_6, exact_Z2_4xZ4, exact_Z2_3xZ8, exact_Z2_2xZ4_2, exact_Z2_2xZ16,
   exact_Z2xZ32, exact_Z2xZ4xZ8, upper_Z64_26⟩

end Order64AbelianExt
