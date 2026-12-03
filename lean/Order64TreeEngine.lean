/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`Classical.choice`
(`[propext, Quot.sound]` only) Lean 4.35.0 proof engine for closing the final 3 of 11
abelian groups of order 64 (`Z_64 = 24`, `Z_8 × Z_8 = 28`, `Z_4 × Z_16 = 26`).

Provides:
1. Generic bijection invariance, cardinality splitting (`Fin 32`, `Fin 64`), and balanced
   witness lookup BST (`WitTree`).
2. 16-bit mask arithmetic and structurally recursive DFS engines (`dfsAll16`, `dfsAll16Adj`,
   `dfsNoO16Parity`) for enumerating cosets and proving the `z2x16_no_7_7` obstruction.
3. 32-bit dynamic clique-cover refutation tree engine (`RefuteTree32` / `checkRefute32`)
   supporting 4-AP unit propagation (`banAP`), dynamic 2-hit 4-AP conflict edges (`edgeAP`),
   global clique-cover bounds (`cover`), subcoset-capped clique-cover bounds (`coverSplit`),
   and adjacency-propagating branching (`branch`).
-/

import Order64Abelian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000

namespace Order64TreeEngine

open Order64Abelian

/-! ## Section 1. Generic `Nodup`, Bijection, and Cardinality Splitting Helpers -/

theorem nodup_filter {α : Type} (p : α → Bool) :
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

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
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

theorem subsetCard_comp_bij {n : Nat} (f fInv : Fin n → Fin n)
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

theorem ap4Free_comp_equiv {n : Nat} (G : FinGroup n)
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

theorem card_split_two {m n : Nat} (e o : Fin m → Fin n)
    (he_inj : ∀ x y, e x = e y → x = y)
    (ho_inj : ∀ x y, o x = o y → x = y)
    (hdisj : ∀ x y, e x ≠ o y)
    (hcover : ∀ z : Fin n, (∃ x, e x = z) ∨ (∃ x, o x = z))
    (S : Fin n → Bool) :
    subsetCard S = subsetCard (fun x => S (e x)) + subsetCard (fun x => S (o x)) := by
  unfold subsetCard
  let Le := ((List.finRange m).filter (fun x => S (e x))).map e
  let Lo := ((List.finRange m).filter (fun x => S (o x))).map o
  let L1 := Le ++ Lo
  let L2 := (List.finRange n).filter S
  have hnodE : Le.Nodup := nodup_map_inj he_inj _ (nodup_filter _ _ (List.nodup_finRange m))
  have hnodO : Lo.Nodup := nodup_map_inj ho_inj _ (nodup_filter _ _ (List.nodup_finRange m))
  have hnod1 : L1.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodE, hnodO, fun z hzE w hzO hzw => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hzE
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hzO
    exact hdisj x y hzw
  have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange n)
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

theorem exists_true_of_card_pos {n : Nat} {A : Fin n → Bool}
    (hpos : 0 < subsetCard A) : ∃ x : Fin n, A x = true := by
  unfold subsetCard at hpos
  cases h : (List.finRange n).filter A with
  | nil => rw [h] at hpos; simp at hpos
  | cons x _ =>
    have hx : x ∈ (List.finRange n).filter A := by rw [h]; simp
    exact ⟨x, (List.mem_filter.mp hx).2⟩

theorem ap4Free_of_emb {m n : Nat} (H : FinGroup m) (G : FinGroup n)
    (emb : Fin m → Fin n)
    (hinj : ∀ x y, emb x = emb y → x = y)
    (hpres : ∀ a g : Fin m, ∃ g' : Fin n,
      emb (H.mul a g) = G.mul (emb a) g' ∧
      emb (H.mul (H.mul a g) g) = G.mul (G.mul (emb a) g') g' ∧
      emb (H.mul (H.mul (H.mul a g) g) g) = G.mul (G.mul (G.mul (emb a) g') g') g')
    {S : Fin n → Bool} (hfree : G.AP4Free S) :
    H.AP4Free (fun x => S (emb x)) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  obtain ⟨g', ht1, ht2, ht3⟩ := hpres a g
  apply hfree
  refine ⟨emb a, g', m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht1]; exact m1
  · rw [← ht2]; exact m2
  · rw [← ht3]; exact m3
  · intro h; exact d01 (hinj _ _ (h.trans ht1.symm))
  · intro h; exact d02 (hinj _ _ (h.trans ht2.symm))
  · intro h; exact d03 (hinj _ _ (h.trans ht3.symm))
  · intro h; exact d12 (hinj _ _ (ht1.trans (h.trans ht2.symm)))
  · intro h; exact d13 (hinj _ _ (ht1.trans (h.trans ht3.symm)))
  · intro h; exact d23 (hinj _ _ (ht2.trans (h.trans ht3.symm)))

/-! ## Section 2. Balanced Witness BST & `n`-Bit Mask Arithmetic -/

inductive WitTree where
  | leaf : WitTree
  | node (key val : Nat) (l r : WitTree) : WitTree

def witLookup : WitTree → Nat → Option Nat
  | .leaf, _ => none
  | .node k v l r, x =>
    if x < k then witLookup l x
    else if k < x then witLookup r x
    else some v

def maskNAux {n : Nat} (A : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => maskNAux A k (by omega) + (A ⟨k, by omega⟩).toNat * 2 ^ k

def maskN {n : Nat} (A : Fin n → Bool) : Nat := maskNAux A n (Nat.le_refl n)

theorem maskNAux_lt {n : Nat} (A : Fin n → Bool) : ∀ k (hk : k ≤ n), maskNAux A k hk < 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [maskNAux]
  | succ k ih =>
    intro hk
    simp only [maskNAux, Nat.pow_succ]
    have hprev := ih (by omega)
    cases A ⟨k, by omega⟩ <;> simp <;> omega

theorem testBit_eq_div_mod (m i : Nat) :
    m.testBit i = ((m / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (m / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

theorem maskNAux_bit {n : Nat} (A : Fin n → Bool) :
    ∀ k (hk : k ≤ n) (i : Fin n), i.val < k → (maskNAux A k hk).testBit i.val = A i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    rw [testBit_eq_div_mod]
    unfold maskNAux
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
      have hlt : maskNAux A k (by omega) < 2 ^ k := maskNAux_lt A k (by omega)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add, hfi]
      cases A ⟨k, by omega⟩ <;> decide

theorem maskN_bit {n : Nat} (A : Fin n → Bool) (i : Fin n) :
    (maskN A).testBit i.val = A i :=
  maskNAux_bit A n (Nat.le_refl n) i i.isLt

theorem maskN_eq_of_bits {n : Nat} {m : Nat} (hlt : m < 2 ^ n) (A : Fin n → Bool)
    (hbits : ∀ i : Fin n, m.testBit i.val = A i) : m = maskN A := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [maskN_bit A ⟨k, hk⟩]; exact hbits ⟨k, hk⟩
  · have hge : n ≤ k := by omega
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    have h1 : m < 2 ^ k := Nat.lt_of_lt_of_le hlt hpow
    have h2 : maskN A < 2 ^ k := Nat.lt_of_lt_of_le (maskNAux_lt A n (Nat.le_refl n)) hpow
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem testBit_one_shiftLeft (u v : Nat) :
    (1 <<< u).testBit v = decide (u = v) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : u = v
  · subst h; simp
  · by_cases hle : u ≤ v
    · have hne : v - u ≠ 0 := by omega
      have htb : (1 : Nat).testBit (v - u) = false := by
        cases hv : v - u with
        | zero => exact absurd hv hne
        | succ k =>
          rw [testBit_eq_div_mod]
          have hgt : 1 < 2 ^ (k + 1) := by
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [Nat.pow_succ]; omega
          rw [Nat.div_eq_of_lt hgt]; decide
      simp [hle, h, htb]
    · simp [hle, h]

/-! ## Section 3. 16-Bit DFS Enumeration & Parity-Constrained Refutation -/

def countAvail16 (forb : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, pos => (if forb.testBit pos then 0 else 1) + countAvail16 forb rem (pos + 1)

def countAvailMask (mask forb : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, pos =>
    (if mask.testBit pos && !forb.testBit pos then 1 else 0) +
    countAvailMask mask forb rem (pos + 1)

theorem countAvail16_zero (rem pos : Nat) : countAvail16 0 rem pos = rem := by
  induction rem generalizing pos with
  | zero => rfl
  | succ r ih => simp [countAvail16, ih]; omega

theorem card_prefix_next {n : Nat} (A : Fin n → Bool) (pos : Nat) (hplt : pos < n) :
    ((List.finRange n).filter (fun i => decide (i.val < pos + 1) && A i)).length =
    ((List.finRange n).filter (fun i => decide (i.val < pos) && A i)).length +
    (A ⟨pos, hplt⟩).toNat := by
  have haux : ∀ l : List (Fin n), l.Nodup →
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
  have := haux (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using this

theorem card_split_pos {n : Nat} (A : Fin n → Bool) (pos : Nat) :
    subsetCard A =
      ((List.finRange n).filter (fun i => decide (i.val < pos) && A i)).length +
      ((List.finRange n).filter (fun i => decide (pos ≤ i.val) && A i)).length := by
  unfold subsetCard
  have haux : ∀ l : List (Fin n),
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
  exact haux (List.finRange n)

theorem countAvailMask_ge_subset {n : Nat} (O : Fin n → Bool) (mask forb : Nat)
    (hforb : ∀ i : Fin n, forb.testBit i.val = true → O i = false) :
    ∀ rem (p : Nat), p + rem = n →
      ((List.finRange n).filter (fun i => decide (p ≤ i.val) && mask.testBit i.val && O i)).length ≤
      countAvailMask mask forb rem p := by
  intro rem
  induction rem with
  | zero =>
    intro p hp
    have hn : p = n := by omega
    subst p
    have hemp : (List.finRange n).filter (fun i : Fin n => decide (n ≤ i.val) && mask.testBit i.val && O i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      have hnot : ¬ n ≤ i.val := by omega
      simp [hnot]
    rw [hemp]; simp [countAvailMask]
  | succ r ih =>
    intro p hp
    have hplt : p < n := by omega
    have hsplit : ∀ l : List (Fin n), l.Nodup →
        (l.filter (fun i => decide (p ≤ i.val) && mask.testBit i.val && O i)).length ≤
        (if mask.testBit p && O ⟨p, hplt⟩ then 1 else 0) +
        (l.filter (fun i => decide (p + 1 ≤ i.val) && mask.testBit i.val && O i)).length := by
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
          have hxs_eq : xs.filter (fun i => decide (p ≤ i.val) && mask.testBit i.val && O i) =
              xs.filter (fun i => decide (p + 1 ≤ i.val) && mask.testBit i.val && O i) := by
            apply List.filter_congr
            intro y hy
            have hne : y.val ≠ p := fun hv => hnod.1 ((show y = ⟨p, hplt⟩ from Fin.ext hv) ▸ hy)
            by_cases hle : p ≤ y.val
            · have hle' : p + 1 ≤ y.val := by omega
              simp [hle, hle']
            · have hle' : ¬ p + 1 ≤ y.val := by omega
              simp [hle, hle']
          rw [hxs_eq]
          simp only [h1, h2, Bool.true_and, Bool.false_and]
          cases (mask.testBit p && O ⟨p, hplt⟩) <;> simp <;> omega
        · have heq : decide (p ≤ x.val) = decide (p + 1 ≤ x.val) := by
            by_cases h : p ≤ x.val
            · have h' : p + 1 ≤ x.val := by omega
              simp [h, h']
            · have h' : ¬ p + 1 ≤ x.val := by omega
              simp [h, h']
          rw [heq]
          have ihv := ihx hnod.2
          cases (decide (p + 1 ≤ x.val) && mask.testBit x.val && O x) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have h1 := hsplit (List.finRange n) (List.nodup_finRange n)
    have h2 := ih (p + 1) (by omega)
    have hfp : (if mask.testBit p && O ⟨p, hplt⟩ then 1 else 0) ≤
               (if mask.testBit p && !forb.testBit p then 1 else 0) := by
      cases hm : mask.testBit p
      · simp
      · cases hf : forb.testBit p
        · cases O ⟨p, hplt⟩ <;> decide
        · have := hforb ⟨p, hplt⟩ hf
          simp [this]
    unfold countAvailMask
    omega

theorem countAvail16_ge_subset (O : Fin 16 → Bool) (forb : Nat)
    (hforb : ∀ i : Fin 16, forb.testBit i.val = true → O i = false) :
    ∀ rem (p : Nat), p + rem = 16 →
      ((List.finRange 16).filter (fun i => decide (p ≤ i.val) && O i)).length ≤ countAvail16 forb rem p := by
  intro rem p hp
  have hmask : ∀ q (hq : q < 16), (0xFFFF : Nat).testBit q = true := by
    intro q hq
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
           q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have heq_cnt : ∀ r q, q + r = 16 → countAvailMask 0xFFFF forb r q = countAvail16 forb r q := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro q hq
      unfold countAvailMask countAvail16
      rw [hmask q (by omega), Bool.true_and, ih (q + 1) (by omega)]
      cases forb.testBit q <;> rfl
  rw [← heq_cnt rem p hp]
  have hfl : (List.finRange 16).filter (fun i => decide (p ≤ i.val) && O i) =
             (List.finRange 16).filter (fun i => decide (p ≤ i.val) && (0xFFFF : Nat).testBit i.val && O i) := by
    apply List.filter_congr
    intro i _
    rw [hmask i.val i.isLt, Bool.and_true]
  rw [hfl]
  exact countAvailMask_ge_subset O 0xFFFF forb hforb rem p hp

/-- Check that every `(a, b, c) ∈ byMax p` forms a valid 4-AP with `p` in `G : FinGroup 16`. -/
def checkByMaxValid16 (G : FinGroup 16) (byMax : Nat → List (Nat × Nat × Nat)) : Bool :=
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

theorem byMax16_legal_of_ap4Free (G : FinGroup 16) (byMax : Nat → List (Nat × Nat × Nat))
    (hvalid : checkByMaxValid16 G byMax = true)
    (A : Fin 16 → Bool) (hfree : G.AP4Free A) :
    ∀ p (hp : p < 16), A ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((maskNAux A p (by omega)).testBit t.1 &&
          (maskNAux A p (by omega)).testBit t.2.1 &&
          (maskNAux A p (by omega)).testBit t.2.2) = true := by
  intro p hp hAp ⟨a, b, c⟩ hmem
  unfold checkByMaxValid16 at hvalid
  have hpv := List.all_eq_true.mp hvalid ⟨p, hp⟩ (List.mem_finRange _)
  have htv := List.all_eq_true.mp hpv (a, b, c) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htv
  obtain ⟨⟨⟨hap, hbp⟩, hcp⟩, hany⟩ := htv
  have ha16 : a < 16 := by omega
  have hb16 : b < 16 := by omega
  have hc16 : c < 16 := by omega
  rw [maskNAux_bit A p (by omega) ⟨a, ha16⟩ hap,
      maskNAux_bit A p (by omega) ⟨b, hb16⟩ hbp,
      maskNAux_bit A p (by omega) ⟨c, hc16⟩ hcp]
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

/-- Structurally recursive DFS enumerating all `byMax`-legal + `adj`-independent subsets of `Fin 16`
of size `≥ minSz`, invoking `checkLeaf cnt mask` at every valid leaf. -/
def dfsAll16Adj (byMax : Nat → List (Nat × Nat × Nat)) (adj : List Nat) (minSz : Nat)
    (checkLeaf : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, mask, _, cnt => if minSz ≤ cnt then checkLeaf cnt mask else true
  | rem + 1, pos, mask, forb, cnt =>
    if cnt + countAvail16 forb (rem + 1) pos < minSz then true
    else
      let pickOk :=
        if forb.testBit pos then true
        else
          let ok := (byMax pos).all (fun (a, b, c) => !(mask.testBit a && mask.testBit b && mask.testBit c))
          if ok then dfsAll16Adj byMax adj minSz checkLeaf rem (pos + 1) (mask + 2 ^ pos) (forb ||| adj.getD pos 0) (cnt + 1)
          else true
      pickOk && dfsAll16Adj byMax adj minSz checkLeaf rem (pos + 1) mask forb cnt

theorem dfsAll16Adj_sound (byMax : Nat → List (Nat × Nat × Nat)) (adj : List Nat) (minSz : Nat)
    (checkLeaf : Nat → Nat → Bool)
    (A : Fin 16 → Bool)
    (hlegal : ∀ p (hp : p < 16), A ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((maskNAux A p (by omega)).testBit t.1 &&
          (maskNAux A p (by omega)).testBit t.2.1 &&
          (maskNAux A p (by omega)).testBit t.2.2) = true)
    (hadj : ∀ (p : Nat) (hp : p < 16) (q : Fin 16),
      A ⟨p, hp⟩ = true → (adj.getD p 0).testBit q.val = true → A q = false)
    (hcard : minSz ≤ subsetCard A)
    (hchk : dfsAll16Adj byMax adj minSz checkLeaf 16 0 0 0 0 = true) :
    checkLeaf (subsetCard A) (maskN A) = true := by
  have hmain : ∀ rem (pos : Nat) (hpos : pos ≤ 16), pos + rem = 16 →
      ∀ (forb : Nat),
      (∀ q : Fin 16, forb.testBit q.val = true → A q = false) →
      let m := maskNAux A pos hpos
      let c := ((List.finRange 16).filter (fun i => decide (i.val < pos) && A i)).length
      dfsAll16Adj byMax adj minSz checkLeaf rem pos m forb c = true →
      checkLeaf (subsetCard A) (maskN A) = true := by
    intro rem
    induction rem with
    | zero =>
      intro pos hpos hp forb _ m c h
      have h16 : pos = 16 := by omega
      subst h16
      have hc : c = subsetCard A := by
        dsimp only [c, subsetCard]
        apply congrArg List.length
        apply List.filter_congr
        intro i _; simp [i.isLt]
      have hm : m = maskN A := rfl
      unfold dfsAll16Adj at h
      rw [hc, hm] at h
      simp only [hcard, ↓reduceIte] at h
      exact h
    | succ r ih =>
      intro pos hpos hp forb hforb m c h
      have hplt : pos < 16 := by omega
      unfold dfsAll16Adj at h
      have hrem_bound : subsetCard A ≤ c + countAvail16 forb (r + 1) pos := by
        have hsp := card_split_pos A pos
        have hca := countAvail16_ge_subset A forb hforb (r + 1) pos hp
        dsimp only [c]; omega
      have hnot_prune : ¬ (c + countAvail16 forb (r + 1) pos < minSz) := by omega
      simp only [hnot_prune, ↓reduceIte, Bool.and_eq_true] at h
      have hc_next := card_prefix_next A pos hplt
      have hm_next : maskNAux A (pos + 1) (by omega) = m + (A ⟨pos, hplt⟩).toNat * 2 ^ pos := rfl
      cases hAp : A ⟨pos, hplt⟩
      · have hm0 : maskNAux A (pos + 1) (by omega) = m := by rw [hm_next, hAp]; simp
        have hc0 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && A i)).length = c := by
          rw [hc_next, hAp]; simp [c]
        have hrec := ih (pos + 1) (by omega) (by omega) forb hforb
        rw [hm0, hc0] at hrec
        exact hrec h.2
      · have hnotforb : forb.testBit pos = false := by
          cases hf : forb.testBit pos
          · rfl
          · have := hforb ⟨pos, hplt⟩ hf
            rw [hAp] at this; cases this
        have hok : (byMax pos).all (fun (a, b, c) => !(m.testBit a && m.testBit b && m.testBit c)) = true := by
          rw [List.all_eq_true]
          exact hlegal pos hplt hAp
        have h1 := h.1
        simp only [hnotforb, ↓reduceIte, hok] at h1
        have hm1 : maskNAux A (pos + 1) (by omega) = m + 2 ^ pos := by rw [hm_next, hAp]; simp
        have hc1 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && A i)).length = c + 1 := by
          rw [hc_next, hAp]; simp [c]
        have hforb' : ∀ q : Fin 16, (forb ||| adj.getD pos 0).testBit q.val = true → A q = false := by
          intro q hq
          rw [Nat.testBit_or, Bool.or_eq_true] at hq
          rcases hq with hq | hq
          · exact hforb q hq
          · exact hadj pos hplt q hAp hq
        have hrec := ih (pos + 1) (by omega) (by omega) (forb ||| adj.getD pos 0) hforb'
        rw [hm1, hc1] at hrec
        exact hrec h1
  have hc0 : ((List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && A i)).length = 0 := by
    have : (List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && A i) = [] := by
      rw [List.filter_eq_nil_iff]; intro i _; simp
    rw [this]; rfl
  have h0 := hmain 16 0 (by decide) rfl 0 (by intro q hq; simp at hq)
  rw [hc0] at h0
  exact h0 hchk

/-- Variant starting with `0 ∈ A` (`mask = 1`, `cnt = 1`, `pos = 1`, `rem = 15`, `adj = []`). -/
def dfsAll16From1 (byMax : Nat → List (Nat × Nat × Nat)) (minSz : Nat)
    (checkLeaf : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, mask, cnt => if minSz ≤ cnt then checkLeaf cnt mask else true
  | rem + 1, pos, mask, cnt =>
    if cnt + (rem + 1) < minSz then true
    else
      let ok := (byMax pos).all (fun (a, b, c) => !(mask.testBit a && mask.testBit b && mask.testBit c))
      (if ok then dfsAll16From1 byMax minSz checkLeaf rem (pos + 1) (mask + 2 ^ pos) (cnt + 1) else true) &&
      dfsAll16From1 byMax minSz checkLeaf rem (pos + 1) mask cnt

theorem dfsAll16From1_sound (byMax : Nat → List (Nat × Nat × Nat)) (minSz : Nat)
    (checkLeaf : Nat → Nat → Bool)
    (A : Fin 16 → Bool) (hA0 : A ⟨0, by decide⟩ = true)
    (hlegal : ∀ p (hp : p < 16), A ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((maskNAux A p (by omega)).testBit t.1 &&
          (maskNAux A p (by omega)).testBit t.2.1 &&
          (maskNAux A p (by omega)).testBit t.2.2) = true)
    (hcard : minSz ≤ subsetCard A)
    (hchk : dfsAll16From1 byMax minSz checkLeaf 15 1 1 1 = true) :
    checkLeaf (subsetCard A) (maskN A) = true := by
  have hmain : ∀ rem (pos : Nat) (hpos : pos ≤ 16), pos + rem = 16 →
      let m := maskNAux A pos hpos
      let c := ((List.finRange 16).filter (fun i => decide (i.val < pos) && A i)).length
      dfsAll16From1 byMax minSz checkLeaf rem pos m c = true →
      checkLeaf (subsetCard A) (maskN A) = true := by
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
      have hm : m = maskN A := rfl
      unfold dfsAll16From1 at h
      rw [hc, hm] at h
      simp only [hcard, ↓reduceIte] at h
      exact h
    | succ r ih =>
      intro pos hpos hp m c h
      have hplt : pos < 16 := by omega
      unfold dfsAll16From1 at h
      have hrem_bound : subsetCard A ≤ c + (r + 1) := by
        have hsp := card_split_pos A pos
        have htail := countAvail16_ge_subset A 0 (by intro i hi; simp at hi) (r + 1) pos hp
        rw [countAvail16_zero] at htail
        dsimp only [c]; omega
      have hnot_prune : ¬ (c + (r + 1) < minSz) := by omega
      simp only [hnot_prune, ↓reduceIte, Bool.and_eq_true] at h
      have hc_next := card_prefix_next A pos hplt
      have hm_next : maskNAux A (pos + 1) (by omega) = m + (A ⟨pos, hplt⟩).toNat * 2 ^ pos := rfl
      cases hAp : A ⟨pos, hplt⟩
      · have hm0 : maskNAux A (pos + 1) (by omega) = m := by rw [hm_next, hAp]; simp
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
        have hm1 : maskNAux A (pos + 1) (by omega) = m + 2 ^ pos := by rw [hm_next, hAp]; simp
        have hc1 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && A i)).length = c + 1 := by
          rw [hc_next, hAp]; simp [c]
        have hrec := ih (pos + 1) (by omega) (by omega)
        rw [hm1, hc1] at hrec
        exact hrec h1
  have hm1 : maskNAux A 1 (by decide) = 1 := by
    change maskNAux A 0 (by decide) + (A ⟨0, by decide⟩).toNat * 2 ^ 0 = 1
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

/-- Parity-constrained 16-bit DFS refuting any `byMax`-legal + `adj`-independent subset `O ⊆ Fin 16`
having `≥ needEv` even indices (`0x5555`) AND `≥ needOd` odd indices (`0xAAAA`).
Used for the `z2x16_no_7_7` structural lemma eliminating Case H2 and Case 3 of `Z_4 × Z_16`. -/
def dfsNoO16Parity (byMax : Nat → List (Nat × Nat × Nat)) (adj : List Nat) (needEv needOd : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, cev, cod => decide (cev < needEv || cod < needOd)
  | rem + 1, pos, mask, forb, cev, cod =>
    if needEv ≤ cev && needOd ≤ cod then false
    else if cev + countAvailMask 0x5555 forb (rem + 1) pos < needEv then true
    else if cod + countAvailMask 0xAAAA forb (rem + 1) pos < needOd then true
    else
      let pickOk :=
        if forb.testBit pos then true
        else
          let ok := (byMax pos).all (fun (a, b, c) => !(mask.testBit a && mask.testBit b && mask.testBit c))
          if ok then
            let cev' := if (0x5555 : Nat).testBit pos then cev + 1 else cev
            let cod' := if (0xAAAA : Nat).testBit pos then cod + 1 else cod
            dfsNoO16Parity byMax adj needEv needOd rem (pos + 1) (mask + 2 ^ pos) (forb ||| adj.getD pos 0) cev' cod'
          else true
      pickOk && dfsNoO16Parity byMax adj needEv needOd rem (pos + 1) mask forb cev cod

private theorem card_mask_split_pos {n : Nat} (A : Fin n → Bool) (mask : Nat) (pos : Nat) :
    ((List.finRange n).filter (fun i => mask.testBit i.val && A i)).length =
      ((List.finRange n).filter (fun i => decide (i.val < pos) && mask.testBit i.val && A i)).length +
      ((List.finRange n).filter (fun i => decide (pos ≤ i.val) && mask.testBit i.val && A i)).length := by
  have haux : ∀ l : List (Fin n),
      (l.filter (fun i => mask.testBit i.val && A i)).length =
      (l.filter (fun i => decide (i.val < pos) && mask.testBit i.val && A i)).length +
      (l.filter (fun i => decide (pos ≤ i.val) && mask.testBit i.val && A i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hlt : x.val < pos
      · have hge : ¬ pos ≤ x.val := by omega
        simp only [hlt, hge, decide_true, decide_false, Bool.true_and, Bool.false_and]
        cases (mask.testBit x.val && A x) <;> simp <;> omega
      · have hge : pos ≤ x.val := by omega
        simp only [hlt, hge, decide_false, decide_true, Bool.false_and, Bool.true_and]
        cases (mask.testBit x.val && A x) <;> simp <;> omega
  exact haux (List.finRange n)

private theorem card_mask_prefix_next {n : Nat} (A : Fin n → Bool) (mask : Nat) (pos : Nat) (hplt : pos < n) :
    ((List.finRange n).filter (fun i => decide (i.val < pos + 1) && mask.testBit i.val && A i)).length =
    ((List.finRange n).filter (fun i => decide (i.val < pos) && mask.testBit i.val && A i)).length +
    (if mask.testBit pos && A ⟨pos, hplt⟩ then 1 else 0) := by
  have haux := card_prefix_next (fun i : Fin n => mask.testBit i.val && A i) pos hplt
  have heq1 : (List.finRange n).filter (fun i => decide (i.val < pos + 1) && (mask.testBit i.val && A i)) =
              (List.finRange n).filter (fun i => decide (i.val < pos + 1) && mask.testBit i.val && A i) := by
    apply List.filter_congr; intro i _; rw [Bool.and_assoc]
  have heq2 : (List.finRange n).filter (fun i => decide (i.val < pos) && (mask.testBit i.val && A i)) =
              (List.finRange n).filter (fun i => decide (i.val < pos) && mask.testBit i.val && A i) := by
    apply List.filter_congr; intro i _; rw [Bool.and_assoc]
  rw [heq1, heq2] at haux
  rw [haux]
  cases (mask.testBit pos && A ⟨pos, hplt⟩) <;> rfl

theorem dfsNoO16Parity_sound (byMax : Nat → List (Nat × Nat × Nat)) (adj : List Nat) (needEv needOd : Nat)
    (O : Fin 16 → Bool)
    (hlegal : ∀ p (hp : p < 16), O ⟨p, hp⟩ = true →
      ∀ t ∈ byMax p,
        !((maskNAux O p (by omega)).testBit t.1 &&
          (maskNAux O p (by omega)).testBit t.2.1 &&
          (maskNAux O p (by omega)).testBit t.2.2) = true)
    (hadj : ∀ (p : Nat) (hp : p < 16) (q : Fin 16),
      O ⟨p, hp⟩ = true → (adj.getD p 0).testBit q.val = true → O q = false)
    (hev : needEv ≤ ((List.finRange 16).filter (fun i => (0x5555 : Nat).testBit i.val && O i)).length)
    (hod : needOd ≤ ((List.finRange 16).filter (fun i => (0xAAAA : Nat).testBit i.val && O i)).length)
    (hchk : dfsNoO16Parity byMax adj needEv needOd 16 0 0 0 0 0 = true) : False := by
  have hmain : ∀ rem (pos : Nat) (hpos : pos ≤ 16), pos + rem = 16 →
      ∀ (forb : Nat),
      (∀ q : Fin 16, forb.testBit q.val = true → O q = false) →
      let m := maskNAux O pos hpos
      let cev := ((List.finRange 16).filter (fun i => decide (i.val < pos) && (0x5555 : Nat).testBit i.val && O i)).length
      let cod := ((List.finRange 16).filter (fun i => decide (i.val < pos) && (0xAAAA : Nat).testBit i.val && O i)).length
      dfsNoO16Parity byMax adj needEv needOd rem pos m forb cev cod = true → False := by
    intro rem
    induction rem with
    | zero =>
      intro pos hpos hp forb _ m cev cod h
      have h16 : pos = 16 := by omega
      subst h16
      have hce : cev = ((List.finRange 16).filter (fun i => (0x5555 : Nat).testBit i.val && O i)).length := by
        dsimp only [cev]; apply congrArg List.length; apply List.filter_congr; intro i _; simp [i.isLt]
      have hco : cod = ((List.finRange 16).filter (fun i => (0xAAAA : Nat).testBit i.val && O i)).length := by
        dsimp only [cod]; apply congrArg List.length; apply List.filter_congr; intro i _; simp [i.isLt]
      unfold dfsNoO16Parity at h
      rw [hce, hco] at h
      have hlt := of_decide_eq_true h
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hlt
      omega
    | succ r ih =>
      intro pos hpos hp forb hforb m cev cod h
      have hplt : pos < 16 := by omega
      unfold dfsNoO16Parity at h
      by_cases hboth : needEv ≤ cev ∧ needOd ≤ cod
      · have hb : (decide (needEv ≤ cev) && decide (needOd ≤ cod)) = true := by
          simp [hboth.1, hboth.2]
        simp [hb] at h
      · have hnb : (decide (needEv ≤ cev) && decide (needOd ≤ cod)) = false := by
          by_cases h1 : needEv ≤ cev
          · have h2 : ¬ needOd ≤ cod := fun hc => hboth ⟨h1, hc⟩
            simp [h1, h2]
          · simp [h1]
        have hremEv : ((List.finRange 16).filter (fun i => (0x5555 : Nat).testBit i.val && O i)).length ≤
            cev + countAvailMask 0x5555 forb (r + 1) pos := by
          have hsp := card_mask_split_pos O 0x5555 pos
          have hca := countAvailMask_ge_subset O 0x5555 forb hforb (r + 1) pos hp
          dsimp only [cev]; omega
        have hremOd : ((List.finRange 16).filter (fun i => (0xAAAA : Nat).testBit i.val && O i)).length ≤
            cod + countAvailMask 0xAAAA forb (r + 1) pos := by
          have hsp := card_mask_split_pos O 0xAAAA pos
          have hca := countAvailMask_ge_subset O 0xAAAA forb hforb (r + 1) pos hp
          dsimp only [cod]; omega
        have hnp1 : ¬ (cev + countAvailMask 0x5555 forb (r + 1) pos < needEv) := by omega
        have hnp2 : ¬ (cod + countAvailMask 0xAAAA forb (r + 1) pos < needOd) := by omega
        simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnp1, hnp2, Bool.and_eq_true] at h
        have hce_next := card_mask_prefix_next O 0x5555 pos hplt
        have hco_next := card_mask_prefix_next O 0xAAAA pos hplt
        have hm_next : maskNAux O (pos + 1) (by omega) = m + (O ⟨pos, hplt⟩).toNat * 2 ^ pos := rfl
        cases hOp : O ⟨pos, hplt⟩
        · have hm0 : maskNAux O (pos + 1) (by omega) = m := by rw [hm_next, hOp]; simp
          have hce0 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && (0x5555 : Nat).testBit i.val && O i)).length = cev := by
            rw [hce_next, hOp]; simp [cev]
          have hco0 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && (0xAAAA : Nat).testBit i.val && O i)).length = cod := by
            rw [hco_next, hOp]; simp [cod]
          have hrec := ih (pos + 1) (by omega) (by omega) forb hforb
          rw [hm0, hce0, hco0] at hrec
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
          have hm1 : maskNAux O (pos + 1) (by omega) = m + 2 ^ pos := by rw [hm_next, hOp]; simp
          have hce1 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && (0x5555 : Nat).testBit i.val && O i)).length =
              if (0x5555 : Nat).testBit pos then cev + 1 else cev := by
            rw [hce_next, hOp]; cases (0x5555 : Nat).testBit pos <;> simp [cev]
          have hco1 : ((List.finRange 16).filter (fun i => decide (i.val < pos + 1) && (0xAAAA : Nat).testBit i.val && O i)).length =
              if (0xAAAA : Nat).testBit pos then cod + 1 else cod := by
            rw [hco_next, hOp]; cases (0xAAAA : Nat).testBit pos <;> simp [cod]
          have hforb' : ∀ q : Fin 16, (forb ||| adj.getD pos 0).testBit q.val = true → O q = false := by
            intro q hq
            rw [Nat.testBit_or, Bool.or_eq_true] at hq
            rcases hq with hq | hq
            · exact hforb q hq
            · exact hadj pos hplt q hOp hq
          have hrec := ih (pos + 1) (by omega) (by omega) (forb ||| adj.getD pos 0) hforb'
          rw [hm1, hce1, hco1] at hrec
          exact hrec h1
  have hce0 : ((List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && (0x5555 : Nat).testBit i.val && O i)).length = 0 := by
    have : (List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && (0x5555 : Nat).testBit i.val && O i) = [] := by
      rw [List.filter_eq_nil_iff]; intro i _; simp
    rw [this]; rfl
  have hco0 : ((List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && (0xAAAA : Nat).testBit i.val && O i)).length = 0 := by
    have : (List.finRange 16).filter (fun i : Fin 16 => decide (i.val < 0) && (0xAAAA : Nat).testBit i.val && O i) = [] := by
      rw [List.filter_eq_nil_iff]; intro i _; simp
    rw [this]; rfl
  have h0 := hmain 16 0 (by decide) rfl 0 (by intro q hq; simp at hq)
  rw [hce0, hco0] at h0
  exact h0 hchk

/-! ## Section 4. 32-Bit Dynamic Clique-Cover Refutation Tree Engine (`RefuteTree32`) -/

/-- Compact 32-bit refutation tree supporting:
- `cover cliques`: global clique-cover bound on `avail = Fin 32 \ (inM ∪ outM)`,
- `coverSplit cliques0 cliques1`: subcoset-capped clique-cover bound on `mask0` and `mask1`,
- `banAP a g next`: unit propagation from a 3-hit 4-AP (or immediate 4-hit contradiction),
- `edgeAP a g next`: dynamic conflict edge from a 2-hit 4-AP,
- `branch v tIn tOut`: case split on `O v` with automatic `adj[v]` propagation into `outM`. -/
inductive RefuteTree32 where
  | cover (cliques : List Nat) : RefuteTree32
  | coverSplit (cliques0 cliques1 : List Nat) : RefuteTree32
  | banAP (a g : Nat) (next : RefuteTree32) : RefuteTree32
  | edgeAP (a g : Nat) (next : RefuteTree32) : RefuteTree32
  | branch (v : Nat) (tIn tOut : RefuteTree32) : RefuteTree32

/-- Invariant: `inM` bits are forced true in `O`, `outM` bits are forced false in `O`. -/
def MasksAgree32 (O : Fin 32 → Bool) (inM outM : Nat) : Prop :=
  (∀ i : Fin 32, inM.testBit i.val = true → O i = true) ∧
  (∀ i : Fin 32, outM.testBit i.val = true → O i = false)

/-- Invariant: `adj` encodes sound pairwise conflicts in `O`. -/
def AdjSound32 (O : Fin 32 → Bool) (adj : List Nat) : Prop :=
  ∀ u v : Fin 32, (adj.getD u.val 0).testBit v.val = true → O u = true → O v = false

/-- Masked cardinality `|O ∩ mask|` on `Fin 32`. -/
def cardMask32 (O : Fin 32 → Bool) (mask : Nat) : Nat :=
  ((List.finRange 32).filter (fun i => mask.testBit i.val && O i)).length

/-- Count set bits of `m` in `[pos, pos + rem)`. -/
def countBitsAux (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, pos => (if m.testBit pos then 1 else 0) + countBitsAux m rem (pos + 1)

def countBits32 (m : Nat) : Nat := countBitsAux m 32 0

/-- Count positions `i ∈ [pos, pos + rem)` where `mask.testBit i = true` and `forb.testBit i = false`. -/
def countUncovAux (mask forb : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, pos =>
    (if mask.testBit pos && !forb.testBit pos then 1 else 0) + countUncovAux mask forb rem (pos + 1)

def countUncov32 (mask forb : Nat) : Nat := countUncovAux mask forb 32 0

/-- O(32) structural clique check: every pair of distinct set bits in `c` is adjacent in `adj`. -/
def isCliqueAux (c : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | u, row :: rows =>
    (if c.testBit u then (c &&& (row ||| (1 <<< u))) == c else true) &&
    isCliqueAux c (u + 1) rows

def isClique32 (adj : List Nat) (c : Nat) : Bool :=
  (adj.length == 32) && isCliqueAux c 0 adj

def allCliques32 (adj : List Nat) (cliques : List Nat) : Bool :=
  cliques.all (isClique32 adj)

def unionMask (cliques : List Nat) : Nat :=
  cliques.foldl (· ||| ·) 0

/-- Add undirected edge `(u, v)` to length-32 adjacency list. -/
def listOrAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | r :: rs, 0, bit => (r ||| bit) :: rs
  | r :: rs, k + 1, bit => r :: listOrAt rs k bit

def addEdge32 (adj : List Nat) (u v : Nat) : List Nat :=
  listOrAt (listOrAt adj u (1 <<< v)) v (1 <<< u)

/-- Pure kernel verifier for `RefuteTree32`. -/
def checkRefute32 (G : FinGroup 32) (mask0 mask1 : Nat) (cap0 cap1 needO : Nat) :
    Nat → Nat → List Nat → RefuteTree32 → Bool
  | inM, outM, adj, .cover cliques =>
    allCliques32 adj cliques &&
    let cov := unionMask cliques
    let ub := countBits32 inM + cliques.length + countUncov32 0xFFFFFFFF (inM ||| outM ||| cov)
    decide (ub < needO)
  | inM, outM, adj, .coverSplit cliques0 cliques1 =>
    allCliques32 adj cliques0 &&
    allCliques32 adj cliques1 &&
    let cov0 := unionMask cliques0
    let cov1 := unionMask cliques1
    let ub0 := Nat.min cap0 (countBits32 (inM &&& mask0) + cliques0.length + countUncov32 mask0 (inM ||| outM ||| cov0))
    let ub1 := Nat.min cap1 (countBits32 (inM &&& mask1) + cliques1.length + countUncov32 mask1 (inM ||| outM ||| cov1))
    decide (ub0 + ub1 < needO)
  | inM, outM, adj, .banAP a g next =>
    match checkDistinctAP G a g with
    | some (t0, t1, t2, t3) =>
      let b0 := inM.testBit t0.val
      let b1 := inM.testBit t1.val
      let b2 := inM.testBit t2.val
      let b3 := inM.testBit t3.val
      if b0 && b1 && b2 && b3 then true
      else if b0 && b1 && b2 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM (outM ||| (1 <<< t3.val)) adj next
      else if b0 && b1 && b3 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM (outM ||| (1 <<< t2.val)) adj next
      else if b0 && b2 && b3 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM (outM ||| (1 <<< t1.val)) adj next
      else if b1 && b2 && b3 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM (outM ||| (1 <<< t0.val)) adj next
      else false
    | none => false
  | inM, outM, adj, .edgeAP a g next =>
    match checkDistinctAP G a g with
    | some (t0, t1, t2, t3) =>
      let b0 := inM.testBit t0.val
      let b1 := inM.testBit t1.val
      let b2 := inM.testBit t2.val
      let b3 := inM.testBit t3.val
      if b0 && b1 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM (addEdge32 adj t2.val t3.val) next
      else if b0 && b2 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM (addEdge32 adj t1.val t3.val) next
      else if b0 && b3 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM (addEdge32 adj t1.val t2.val) next
      else if b1 && b2 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM (addEdge32 adj t0.val t3.val) next
      else if b1 && b3 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM (addEdge32 adj t0.val t2.val) next
      else if b2 && b3 then checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM (addEdge32 adj t0.val t1.val) next
      else false
    | none => false
  | inM, outM, adj, .branch v tIn tOut =>
    if v < 32 then
      checkRefute32 G mask0 mask1 cap0 cap1 needO (inM ||| (1 <<< v)) (outM ||| adj.getD v 0) adj tIn &&
      checkRefute32 G mask0 mask1 cap0 cap1 needO inM (outM ||| (1 <<< v)) adj tOut
    else false

/-! ### Soundness Proof of `checkRefute32` -/

private theorem listOrAt_length (l : List Nat) (k bit : Nat) :
    (listOrAt l k bit).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons r rs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [listOrAt, ih]

private theorem listOrAt_getD (l : List Nat) (k bit i : Nat) :
    (listOrAt l k bit).getD i 0 =
      if i = k ∧ k < l.length then l.getD i 0 ||| bit else l.getD i 0 := by
  induction l generalizing k i with
  | nil => simp [listOrAt]
  | cons r rs ih =>
    cases k with
    | zero =>
      cases i with
      | zero => simp [listOrAt]
      | succ i' => simp [listOrAt]
    | succ k' =>
      cases i with
      | zero => simp [listOrAt]
      | succ i' =>
        simp only [listOrAt, List.getD_cons_succ, List.length_cons]
        rw [ih k' i']
        by_cases h : i' = k' ∧ k' < rs.length
        · have h' : i' + 1 = k' + 1 ∧ k' + 1 < rs.length + 1 := ⟨by omega, by omega⟩
          simp [h, h']
        · have h' : ¬ (i' + 1 = k' + 1 ∧ k' + 1 < rs.length + 1) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

private theorem addEdge32_length (adj : List Nat) (u v : Nat) :
    (addEdge32 adj u v).length = adj.length := by
  unfold addEdge32
  rw [listOrAt_length, listOrAt_length]

private theorem addEdge32_sound (O : Fin 32 → Bool) (adj : List Nat)
    (hs : AdjSound32 O adj) {u v : Fin 32}
    (huv : O u = true → O v = false) (hvu : O v = true → O u = false) :
    AdjSound32 O (addEdge32 adj u.val v.val) := by
  intro x y hbit hOx
  unfold addEdge32 at hbit
  rw [listOrAt_getD] at hbit
  by_cases h1 : x.val = v.val ∧ v.val < (listOrAt adj u.val (1 <<< v.val)).length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with hleft | hright
    · rw [listOrAt_getD] at hleft
      by_cases h2 : x.val = u.val ∧ u.val < adj.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), Nat.testBit_or, Bool.or_eq_true] at hleft
        rcases hleft with ha | hb
        · exact hs x y ha hOx
        · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hb
          have hxu : x = u := Fin.ext h2.1
          have hyv : y = v := Fin.ext hb.symm
          rw [hxu] at hOx; rw [hyv]; exact huv hOx
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hleft
        exact hs x y hleft hOx
    · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hright
      have hxv : x = v := Fin.ext h1.1
      have hyu : y = u := Fin.ext hright.symm
      rw [hxv] at hOx; rw [hyu]; exact hvu hOx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hbit
    rw [listOrAt_getD] at hbit
    by_cases h2 : x.val = u.val ∧ u.val < adj.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with ha | hb
      · exact hs x y ha hOx
      · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hb
        have hxu : x = u := Fin.ext h2.1
        have hyv : y = v := Fin.ext hb.symm
        rw [hxu] at hOx; rw [hyv]; exact huv hOx
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hbit
      exact hs x y hbit hOx

private theorem isCliqueAux_getD (c : Nat) :
    ∀ (base : Nat) (l : List Nat),
      isCliqueAux c base l = true →
      ∀ (k : Nat), k < l.length →
        c.testBit (base + k) = true →
        (c &&& (l.getD k 0 ||| (1 <<< (base + k)))) = c := by
  intro base l
  induction l generalizing base with
  | nil => intro _ k hk; simp at hk
  | cons row rows ih =>
    intro h k hk hc
    unfold isCliqueAux at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hc ⊢
      have h1 := h.1
      rw [hc] at h1
      simp only [↓reduceIte, beq_iff_eq] at h1
      simpa using h1
    | succ k' =>
      have hk' : k' < rows.length := by simp at hk; omega
      have hbase : base + (k' + 1) = (base + 1) + k' := by omega
      rw [hbase] at hc ⊢
      simpa using ih (base + 1) h.2 k' hk' hc

private theorem isClique32_sound (O : Fin 32 → Bool) (adj : List Nat)
    (hs : AdjSound32 O adj) (c : Nat) (hc : isClique32 adj c = true) :
    ∀ u v : Fin 32, u ≠ v → c.testBit u.val = true → c.testBit v.val = true →
      O u = true → O v = false := by
  intro u v hne hcu hcv hOu
  unfold isClique32 at hc
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  have hrow := isCliqueAux_getD c 0 adj hc.2 u.val (by rw [hc.1]; exact u.isLt) (by simpa using hcu)
  simp only [Nat.zero_add] at hrow
  have htb : (c &&& (adj.getD u.val 0 ||| (1 <<< u.val))).testBit v.val = true := by
    rw [hrow]; exact hcv
  rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at htb
  rcases htb.2 with hadj | hshift
  · exact hs u v hadj hOu
  · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hshift
    exact absurd (Fin.ext hshift) hne

private theorem clique_card_le_one (O : Fin 32 → Bool) (adj : List Nat)
    (hs : AdjSound32 O adj) (c : Nat) (hc : isClique32 adj c = true) :
    ((List.finRange 32).filter (fun i => c.testBit i.val && O i)).length ≤ 1 := by
  have hnod := nodup_filter (fun i : Fin 32 => c.testBit i.val && O i) _ (List.nodup_finRange 32)
  cases h : (List.finRange 32).filter (fun i => c.testBit i.val && O i) with
  | nil => simp
  | cons u rest =>
    cases rest with
    | nil => simp
    | cons v tail =>
      exfalso
      rw [h, List.nodup_cons] at hnod
      have hne : u ≠ v := fun heq => hnod.1 (by simp [heq])
      have hu : u ∈ (List.finRange 32).filter (fun i => c.testBit i.val && O i) := by rw [h]; simp
      have hv : v ∈ (List.finRange 32).filter (fun i => c.testBit i.val && O i) := by rw [h]; simp
      have hpu := (List.mem_filter.mp hu).2
      have hpv := (List.mem_filter.mp hv).2
      rw [Bool.and_eq_true] at hpu hpv
      have hOv_false := isClique32_sound O adj hs c hc u v hne hpu.1 hpv.1 hpu.2
      rw [hpv.2] at hOv_false
      cases hOv_false

private theorem unionMask_foldl_or (cliques : List Nat) (acc : Nat) :
    cliques.foldl (· ||| ·) acc = acc ||| unionMask cliques := by
  induction cliques generalizing acc with
  | nil => simp [unionMask]
  | cons c cs ih =>
    unfold unionMask
    simp only [List.foldl_cons, Nat.zero_or]
    rw [ih (acc ||| c), ih c, Nat.or_assoc]

private theorem testBit_unionMask (cliques : List Nat) (i : Nat) :
    (unionMask cliques).testBit i = true → ∃ c ∈ cliques, c.testBit i = true := by
  induction cliques with
  | nil => intro h; simp [unionMask] at h
  | cons c cs ih =>
    intro h
    have heq : unionMask (c :: cs) = c ||| unionMask cs := by
      unfold unionMask
      simp only [List.foldl_cons, Nat.zero_or]
      exact unionMask_foldl_or cs c
    rw [heq, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hc | hcs
    · exact ⟨c, by simp, hc⟩
    · obtain ⟨c', hmem, hbit⟩ := ih hcs
      exact ⟨c', List.mem_cons_of_mem c hmem, hbit⟩

private theorem filter_or_length_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem filter_mono_length {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hpx : p x
    · cases q x <;> simp <;> omega
    · have hqx : q x = true := h x (by simp) hpx
      simp [hqx]; omega

private theorem cliques_union_card_le (O : Fin 32 → Bool) (adj : List Nat)
    (hs : AdjSound32 O adj) (cliques : List Nat) (hall : allCliques32 adj cliques = true) :
    ((List.finRange 32).filter (fun i => (unionMask cliques).testBit i.val && O i)).length ≤
    cliques.length := by
  induction cliques with
  | nil =>
    have : (List.finRange 32).filter (fun i : Fin 32 => (unionMask []).testBit i.val && O i) = [] := by
      rw [List.filter_eq_nil_iff]; intro i _; simp [unionMask]
    rw [this]; simp
  | cons c cs ih =>
    have hall' : isClique32 adj c = true ∧ allCliques32 adj cs = true := by
      unfold allCliques32 at hall
      rw [List.all_cons, Bool.and_eq_true] at hall
      exact hall
    have heq : unionMask (c :: cs) = c ||| unionMask cs := by
      unfold unionMask
      simp only [List.foldl_cons, Nat.zero_or]
      exact unionMask_foldl_or cs c
    have hsub : ((List.finRange 32).filter (fun i => (unionMask (c :: cs)).testBit i.val && O i)).length ≤
        ((List.finRange 32).filter (fun i => (c.testBit i.val && O i) || ((unionMask cs).testBit i.val && O i))).length := by
      apply filter_mono_length
      intro i _ hi
      rw [heq, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hi
      rcases hi.1 with h1 | h2
      · simp [h1, hi.2]
      · simp [h2, hi.2]
    have hsplit := filter_or_length_le (List.finRange 32)
      (fun i => c.testBit i.val && O i) (fun i => (unionMask cs).testBit i.val && O i)
    have h1 := clique_card_le_one O adj hs c hall'.1
    have h2 := ih hall'.2
    simp only [List.length_cons]
    omega

private theorem countBitsAux_eq (m : Nat) :
    ∀ rem (p : Nat), p + rem = 32 →
      ((List.finRange 32).filter (fun i => decide (p ≤ i.val) && m.testBit i.val)).length =
      countBitsAux m rem p := by
  intro rem
  induction rem with
  | zero =>
    intro p hp
    have h32 : p = 32 := by omega
    subst h32
    have hemp : (List.finRange 32).filter (fun i : Fin 32 => decide (32 ≤ i.val) && m.testBit i.val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      have hnot : ¬ 32 ≤ i.val := by omega
      simp [hnot]
    rw [hemp]; rfl
  | succ r ih =>
    intro p hp
    have hplt : p < 32 := by omega
    have hsplit : ∀ l : List (Fin 32), l.Nodup →
        (l.filter (fun i => decide (p ≤ i.val) && m.testBit i.val)).length =
        (if ⟨p, hplt⟩ ∈ l ∧ m.testBit p = true then 1 else 0) +
        (l.filter (fun i => decide (p + 1 ≤ i.val) && m.testBit i.val)).length := by
      intro l hnod
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hnod
        simp only [List.filter_cons, List.mem_cons]
        by_cases hxp : x = ⟨p, hplt⟩
        · subst hxp
          have hnotmem : ¬ (⟨p, hplt⟩ ∈ xs) := hnod.1
          have ihv := ihx hnod.2
          have hfalse : ¬ (⟨p, hplt⟩ ∈ xs ∧ m.testBit p = true) := fun h => hnotmem h.1
          simp only [hfalse, ↓reduceIte, Nat.zero_add] at ihv
          have hxs_eq : xs.filter (fun i => decide (p ≤ i.val) && m.testBit i.val) =
              xs.filter (fun i => decide (p + 1 ≤ i.val) && m.testBit i.val) := by
            apply List.filter_congr
            intro y hy
            have hne : y.val ≠ p := fun hv => hnotmem ((show y = ⟨p, hplt⟩ from Fin.ext hv) ▸ hy)
            by_cases hle : p ≤ y.val
            · have hle' : p + 1 ≤ y.val := by omega
              simp [hle, hle']
            · have hle' : ¬ p + 1 ≤ y.val := by omega
              simp [hle, hle']
          rw [hxs_eq]
          have h1 : decide (p ≤ p) = true := decide_eq_true (Nat.le_refl p)
          have h2 : decide (p + 1 ≤ p) = false := decide_eq_false (by omega)
          simp only [h1, h2, Bool.true_and, Bool.false_and, true_or, true_and]
          cases m.testBit p <;> simp <;> omega
        · have hne : x.val ≠ p := fun hv => hxp (Fin.ext hv)
          have heq : decide (p ≤ x.val) = decide (p + 1 ≤ x.val) := by
            by_cases h : p ≤ x.val
            · have h' : p + 1 ≤ x.val := by omega
              simp [h, h']
            · have h' : ¬ p + 1 ≤ x.val := by omega
              simp [h, h']
          have hneq_sym : ¬ (⟨p, hplt⟩ = x) := fun h => hxp h.symm
          rw [heq]
          have ihv := ihx hnod.2
          simp only [hneq_sym, false_or]
          cases (decide (p + 1 ≤ x.val) && m.testBit x.val) <;> simp [ihv] <;> omega
    have h1 := hsplit (List.finRange 32) (List.nodup_finRange 32)
    have h2 := ih (p + 1) (by omega)
    simp only [List.mem_finRange, true_and] at h1
    unfold countBitsAux
    rw [h1, h2]

private theorem countBits32_eq (m : Nat) :
    ((List.finRange 32).filter (fun i => m.testBit i.val)).length = countBits32 m := by
  have h := countBitsAux_eq m 32 0 rfl
  have hf : (List.finRange 32).filter (fun i : Fin 32 => decide (0 ≤ i.val) && m.testBit i.val) =
            (List.finRange 32).filter (fun i : Fin 32 => m.testBit i.val) := by
    apply List.filter_congr; intro i _; simp
  rw [hf] at h
  exact h

private theorem countUncovAux_eq (mask forb : Nat) :
    ∀ rem (p : Nat), p + rem = 32 →
      ((List.finRange 32).filter (fun i => decide (p ≤ i.val) && (mask.testBit i.val && !forb.testBit i.val))).length =
      countUncovAux mask forb rem p := by
  intro rem
  induction rem with
  | zero =>
    intro p hp
    have h32 : p = 32 := by omega
    subst h32
    have hemp : (List.finRange 32).filter (fun i : Fin 32 => decide (32 ≤ i.val) && (mask.testBit i.val && !forb.testBit i.val)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      have hnot : ¬ 32 ≤ i.val := by omega
      simp [hnot]
    rw [hemp]; rfl
  | succ r ih =>
    intro p hp
    have hplt : p < 32 := by omega
    let pred : Fin 32 → Bool := fun i => mask.testBit i.val && !forb.testBit i.val
    have hsplit : ∀ l : List (Fin 32), l.Nodup →
        (l.filter (fun i => decide (p ≤ i.val) && pred i)).length =
        (if ⟨p, hplt⟩ ∈ l ∧ pred ⟨p, hplt⟩ = true then 1 else 0) +
        (l.filter (fun i => decide (p + 1 ≤ i.val) && pred i)).length := by
      intro l hnod
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hnod
        simp only [List.filter_cons, List.mem_cons]
        by_cases hxp : x = ⟨p, hplt⟩
        · subst hxp
          have hnotmem : ¬ (⟨p, hplt⟩ ∈ xs) := hnod.1
          have ihv := ihx hnod.2
          have hfalse : ¬ (⟨p, hplt⟩ ∈ xs ∧ pred ⟨p, hplt⟩ = true) := fun h => hnotmem h.1
          simp only [hfalse, ↓reduceIte, Nat.zero_add] at ihv
          have hxs_eq : xs.filter (fun i => decide (p ≤ i.val) && pred i) =
              xs.filter (fun i => decide (p + 1 ≤ i.val) && pred i) := by
            apply List.filter_congr
            intro y hy
            have hne : y.val ≠ p := fun hv => hnotmem ((show y = ⟨p, hplt⟩ from Fin.ext hv) ▸ hy)
            by_cases hle : p ≤ y.val
            · have hle' : p + 1 ≤ y.val := by omega
              simp [hle, hle']
            · have hle' : ¬ p + 1 ≤ y.val := by omega
              simp [hle, hle']
          rw [hxs_eq]
          have h1 : decide (p ≤ p) = true := decide_eq_true (Nat.le_refl p)
          have h2 : decide (p + 1 ≤ p) = false := decide_eq_false (by omega)
          simp only [h1, h2, Bool.true_and, Bool.false_and, true_or, true_and]
          cases pred ⟨p, hplt⟩ <;> simp <;> omega
        · have hne : x.val ≠ p := fun hv => hxp (Fin.ext hv)
          have heq : decide (p ≤ x.val) = decide (p + 1 ≤ x.val) := by
            by_cases h : p ≤ x.val
            · have h' : p + 1 ≤ x.val := by omega
              simp [h, h']
            · have h' : ¬ p + 1 ≤ x.val := by omega
              simp [h, h']
          have hneq_sym : ¬ (⟨p, hplt⟩ = x) := fun h => hxp h.symm
          rw [heq]
          have ihv := ihx hnod.2
          simp only [hneq_sym, false_or]
          cases (decide (p + 1 ≤ x.val) && pred x) <;> simp [ihv] <;> omega
    have h1 := hsplit (List.finRange 32) (List.nodup_finRange 32)
    have h2 := ih (p + 1) (by omega)
    simp only [List.mem_finRange, true_and] at h1
    unfold countUncovAux
    change ((List.finRange 32).filter (fun i => decide (p ≤ i.val) && pred i)).length = _
    rw [h1]
    change (if pred ⟨p, hplt⟩ = true then 1 else 0) +
           ((List.finRange 32).filter (fun i => decide (p + 1 ≤ i.val) && pred i)).length = _
    rw [h2]

private theorem countUncov32_eq (mask forb : Nat) :
    ((List.finRange 32).filter (fun i => mask.testBit i.val && !forb.testBit i.val)).length =
    countUncov32 mask forb := by
  have h := countUncovAux_eq mask forb 32 0 rfl
  have hf : (List.finRange 32).filter (fun i : Fin 32 => decide (0 ≤ i.val) && (mask.testBit i.val && !forb.testBit i.val)) =
            (List.finRange 32).filter (fun i : Fin 32 => mask.testBit i.val && !forb.testBit i.val) := by
    apply List.filter_congr; intro i _; simp
  rw [hf] at h
  exact h

private theorem cardMask32_cover_bound (O : Fin 32 → Bool) (inM outM mask : Nat)
    (adj : List Nat) (cliques : List Nat)
    (hagree : MasksAgree32 O inM outM)
    (hs : AdjSound32 O adj)
    (hall : allCliques32 adj cliques = true) :
    cardMask32 O mask ≤
      countBits32 (inM &&& mask) + cliques.length + countUncov32 mask (inM ||| outM ||| unionMask cliques) := by
  let cov := unionMask cliques
  let p1 : Fin 32 → Bool := fun i => (inM &&& mask).testBit i.val
  let p2 : Fin 32 → Bool := fun i => cov.testBit i.val && O i
  let p3 : Fin 32 → Bool := fun i => mask.testBit i.val && !(inM ||| outM ||| cov).testBit i.val
  have hmono : cardMask32 O mask ≤
      ((List.finRange 32).filter (fun i => p1 i || (p2 i || p3 i))).length := by
    unfold cardMask32
    apply filter_mono_length
    intro i _ hi
    rw [Bool.and_eq_true] at hi
    have hnotout : outM.testBit i.val = false := by
      cases ho : outM.testBit i.val
      · rfl
      · have := hagree.2 i ho; rw [hi.2] at this; cases this
    cases hin : inM.testBit i.val
    · cases hcov : cov.testBit i.val
      · have hp3 : p3 i = true := by
          dsimp only [p3]
          rw [Nat.testBit_or, Nat.testBit_or, hin, hnotout, hcov]
          simp [hi.1]
        simp [hp3]
      · have hp2 : p2 i = true := by dsimp only [p2]; simp [hcov, hi.2]
        simp [hp2]
    · have hp1 : p1 i = true := by dsimp only [p1]; rw [Nat.testBit_and]; simp [hin, hi.1]
      simp [hp1]
  have h1 := filter_or_length_le (List.finRange 32) p1 (fun i => p2 i || p3 i)
  have h2 := filter_or_length_le (List.finRange 32) p2 p3
  have hb1 : ((List.finRange 32).filter p1).length = countBits32 (inM &&& mask) :=
    countBits32_eq (inM &&& mask)
  have hb2 : ((List.finRange 32).filter p2).length ≤ cliques.length :=
    cliques_union_card_le O adj hs cliques hall
  have hb3 : ((List.finRange 32).filter p3).length = countUncov32 mask (inM ||| outM ||| unionMask cliques) :=
    countUncov32_eq mask (inM ||| outM ||| unionMask cliques)
  omega

private theorem cardMask32_all_eq (O : Fin 32 → Bool) :
    cardMask32 O 0xFFFFFFFF = subsetCard O := by
  unfold cardMask32 subsetCard
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  have hbit : (0xFFFFFFFF : Nat).testBit i.val = true := by
    have hlt := i.isLt
    have hcases : i.val < 32 := hlt
    revert hcases
    generalize i.val = k
    intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
           k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
           k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
           k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hbit, Bool.true_and]

private theorem countBits32_and_all (m : Nat) :
    countBits32 (m &&& 0xFFFFFFFF) = countBits32 m := by
  rw [← countBits32_eq, ← countBits32_eq]
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  rw [Nat.testBit_and]
  have hbit : (0xFFFFFFFF : Nat).testBit i.val = true := by
    have hk := i.isLt
    revert hk; generalize i.val = k; intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
           k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
           k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
           k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hbit, Bool.and_true]

private theorem checkDistinctAP_spec {n : Nat} (G : FinGroup n) (a g : Nat)
    {t0 t1 t2 t3 : Fin n} (h : checkDistinctAP G a g = some (t0, t1, t2, t3)) :
    t1 = G.mul t0 ⟨g, by
      unfold checkDistinctAP at h
      split at h
      · split at h; assumption; cases h
      · cases h⟩ ∧
    t2 = G.mul t1 ⟨g, by
      unfold checkDistinctAP at h
      split at h
      · split at h; assumption; cases h
      · cases h⟩ ∧
    t3 = G.mul t2 ⟨g, by
      unfold checkDistinctAP at h
      split at h
      · split at h; assumption; cases h
      · cases h⟩ ∧
    t0 ≠ t1 ∧ t0 ≠ t2 ∧ t0 ≠ t3 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 := by
  unfold checkDistinctAP at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · rename_i ha hg hcond
        injection h with htuple
        injection htuple with ht0 hrest
        injection hrest with ht1 hrest2
        injection hrest2 with ht2 ht3
        subst ht0 ht1 ht2 ht3
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        exact ⟨rfl, rfl, rfl, hcond.1.1.1.1.1, hcond.1.1.1.1.2, hcond.1.1.1.2,
               hcond.1.1.2, hcond.1.2, hcond.2⟩
      · cases h
    · cases h
  · cases h

private theorem masksAgree32_or_out {O : Fin 32 → Bool} {inM outM : Nat}
    (hagree : MasksAgree32 O inM outM) {v : Fin 32} (hOv : O v = false) :
    MasksAgree32 O inM (outM ||| (1 <<< v.val)) := by
  refine ⟨hagree.1, fun i hi => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h1 | h2
  · exact hagree.2 i h1
  · rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
    have : i = v := Fin.ext h2.symm
    rw [this]; exact hOv

private theorem masksAgree32_or_in_adj {O : Fin 32 → Bool} {inM outM : Nat} {adj : List Nat}
    (hagree : MasksAgree32 O inM outM) (hs : AdjSound32 O adj)
    {v : Fin 32} (hOv : O v = true) :
    MasksAgree32 O (inM ||| (1 <<< v.val)) (outM ||| adj.getD v.val 0) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h1 | h2
    · exact hagree.1 i h1
    · rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
      have : i = v := Fin.ext h2.symm
      rw [this]; exact hOv
  · rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h1 | h2
    · exact hagree.2 i h1
    · exact hs v i h2 hOv

theorem subsetCard_eq_add_partition (O : Fin 32 → Bool) (mask0 mask1 : Nat)
    (hpart : ∀ i : Fin 32,
      (mask0.testBit i.val = true ∧ mask1.testBit i.val = false) ∨
      (mask0.testBit i.val = false ∧ mask1.testBit i.val = true)) :
    subsetCard O = cardMask32 O mask0 + cardMask32 O mask1 := by
  unfold subsetCard cardMask32
  have haux : ∀ l : List (Fin 32),
      (l.filter O).length =
      (l.filter (fun i => mask0.testBit i.val && O i)).length +
      (l.filter (fun i => mask1.testBit i.val && O i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      rcases hpart x with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [h0, h1, Bool.true_and, Bool.false_and]
        cases O x <;> simp <;> omega
      · simp only [h0, h1, Bool.true_and, Bool.false_and]
        cases O x <;> simp <;> omega
  exact haux (List.finRange 32)

/-- **Master Soundness Theorem for `checkRefute32`**:
If `checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM adj t = true`, then NO 4-AP-free
subset `O ⊆ G` agreeing with `(inM, outM, adj)` and satisfying the subcoset caps `(cap0, cap1)`
can have cardinality `≥ needO`. -/
theorem checkRefute32_sound (G : FinGroup 32) (mask0 mask1 : Nat) (cap0 cap1 needO : Nat)
    (O : Fin 32 → Bool) (hfree : G.AP4Free O)
    (hpart : ∀ i : Fin 32,
      (mask0.testBit i.val = true ∧ mask1.testBit i.val = false) ∨
      (mask0.testBit i.val = false ∧ mask1.testBit i.val = true))
    (hcap0 : cardMask32 O mask0 ≤ cap0) (hcap1 : cardMask32 O mask1 ≤ cap1)
    (t : RefuteTree32) :
    ∀ (inM outM : Nat) (adj : List Nat),
      MasksAgree32 O inM outM →
      AdjSound32 O adj →
      checkRefute32 G mask0 mask1 cap0 cap1 needO inM outM adj t = true →
      subsetCard O < needO := by
  induction t with
  | cover cliques =>
    intro inM outM adj hagree hs hchk
    unfold checkRefute32 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hbd := cardMask32_cover_bound O inM outM 0xFFFFFFFF adj cliques hagree hs hchk.1
    rw [cardMask32_all_eq, countBits32_and_all] at hbd
    omega
  | coverSplit cliques0 cliques1 =>
    intro inM outM adj hagree hs hchk
    unfold checkRefute32 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hb0 := cardMask32_cover_bound O inM outM mask0 adj cliques0 hagree hs hchk.1.1
    have hb1 := cardMask32_cover_bound O inM outM mask1 adj cliques1 hagree hs hchk.1.2
    have hsp := subsetCard_eq_add_partition O mask0 mask1 hpart
    have hm0 : cardMask32 O mask0 ≤ Nat.min cap0 (countBits32 (inM &&& mask0) + cliques0.length + countUncov32 mask0 (inM ||| outM ||| unionMask cliques0)) :=
      Nat.le_min.mpr ⟨hcap0, hb0⟩
    have hm1 : cardMask32 O mask1 ≤ Nat.min cap1 (countBits32 (inM &&& mask1) + cliques1.length + countUncov32 mask1 (inM ||| outM ||| unionMask cliques1)) :=
      Nat.le_min.mpr ⟨hcap1, hb1⟩
    omega
  | banAP a g next ih =>
    intro inM outM adj hagree hs hchk
    unfold checkRefute32 at hchk
    cases hAP : checkDistinctAP G a g with
    | none => rw [hAP] at hchk; cases hchk
    | some quad =>
      rcases quad with ⟨t0, t1, t2, t3⟩
      rw [hAP] at hchk
      dsimp only at hchk
      have hspec := checkDistinctAP_spec G a g hAP
      obtain ⟨ht1, ht2, ht3, d01, d02, d03, d12, d13, d23⟩ := hspec
      have h4not : ¬ (O t0 = true ∧ O t1 = true ∧ O t2 = true ∧ O t3 = true) := by
        intro ⟨m0, m1, m2, m3⟩
        apply hfree
        refine ⟨t0, ⟨g, by
          unfold checkDistinctAP at hAP
          split at hAP
          · split at hAP; assumption; cases hAP
          · cases hAP⟩, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← ht1]; exact m1
        · rw [← ht1, ← ht2]; exact m2
        · rw [← ht1, ← ht2, ← ht3]; exact m3
        · rw [← ht1]; exact d01
        · rw [← ht1, ← ht2]; exact d02
        · rw [← ht1, ← ht2, ← ht3]; exact d03
        · rw [← ht1, ← ht2]; exact d12
        · rw [← ht1, ← ht2, ← ht3]; exact d13
        · rw [← ht1, ← ht2, ← ht3]; exact d23
      cases hb0 : inM.testBit t0.val <;>
      cases hb1 : inM.testBit t1.val <;>
      cases hb2 : inM.testBit t2.val <;>
      cases hb3 : inM.testBit t3.val
      all_goals simp [hb0, hb1, hb2, hb3] at hchk
      · -- b1 b2 b3 true => t0 false
        have hO0 : O t0 = false := by
          cases h : O t0; rfl; exact absurd ⟨h, hagree.1 t1 hb1, hagree.1 t2 hb2, hagree.1 t3 hb3⟩ h4not
        exact ih inM (outM ||| (1 <<< t0.val)) adj (masksAgree32_or_out hagree hO0) hs hchk
      · -- b0 b2 b3 true => t1 false
        have hO1 : O t1 = false := by
          cases h : O t1; rfl; exact absurd ⟨hagree.1 t0 hb0, h, hagree.1 t2 hb2, hagree.1 t3 hb3⟩ h4not
        exact ih inM (outM ||| (1 <<< t1.val)) adj (masksAgree32_or_out hagree hO1) hs hchk
      · -- b0 b1 b3 true => t2 false
        have hO2 : O t2 = false := by
          cases h : O t2; rfl; exact absurd ⟨hagree.1 t0 hb0, hagree.1 t1 hb1, h, hagree.1 t3 hb3⟩ h4not
        exact ih inM (outM ||| (1 <<< t2.val)) adj (masksAgree32_or_out hagree hO2) hs hchk
      · -- b0 b1 b2 true => t3 false
        have hO3 : O t3 = false := by
          cases h : O t3; rfl; exact absurd ⟨hagree.1 t0 hb0, hagree.1 t1 hb1, hagree.1 t2 hb2, h⟩ h4not
        exact ih inM (outM ||| (1 <<< t3.val)) adj (masksAgree32_or_out hagree hO3) hs hchk
      · -- all 4 true => immediate contradiction
        exact absurd ⟨hagree.1 t0 hb0, hagree.1 t1 hb1, hagree.1 t2 hb2, hagree.1 t3 hb3⟩ h4not
  | edgeAP a g next ih =>
    intro inM outM adj hagree hs hchk
    unfold checkRefute32 at hchk
    cases hAP : checkDistinctAP G a g with
    | none => rw [hAP] at hchk; cases hchk
    | some quad =>
      rcases quad with ⟨t0, t1, t2, t3⟩
      rw [hAP] at hchk
      dsimp only at hchk
      have hspec := checkDistinctAP_spec G a g hAP
      obtain ⟨ht1, ht2, ht3, d01, d02, d03, d12, d13, d23⟩ := hspec
      have h4not : ¬ (O t0 = true ∧ O t1 = true ∧ O t2 = true ∧ O t3 = true) := by
        intro ⟨m0, m1, m2, m3⟩
        apply hfree
        refine ⟨t0, ⟨g, by
          unfold checkDistinctAP at hAP
          split at hAP
          · split at hAP; assumption; cases hAP
          · cases hAP⟩, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← ht1]; exact m1
        · rw [← ht1, ← ht2]; exact m2
        · rw [← ht1, ← ht2, ← ht3]; exact m3
        · rw [← ht1]; exact d01
        · rw [← ht1, ← ht2]; exact d02
        · rw [← ht1, ← ht2, ← ht3]; exact d03
        · rw [← ht1, ← ht2]; exact d12
        · rw [← ht1, ← ht2, ← ht3]; exact d13
        · rw [← ht1, ← ht2, ← ht3]; exact d23
      have mkEdge : ∀ {p q r s : Fin 32},
          (O p = true → O q = true → O r = true → O s = true → False) →
          inM.testBit p.val = true → inM.testBit q.val = true →
          AdjSound32 O (addEdge32 adj r.val s.val) := by
        intro p q r s hcontra hp hq
        exact addEdge32_sound O adj hs
          (fun hr => by cases hs' : O s; rfl; exact absurd hs' (fun h => hcontra (hagree.1 p hp) (hagree.1 q hq) hr h))
          (fun hs' => by cases hr : O r; rfl; exact absurd hr (fun h => hcontra (hagree.1 p hp) (hagree.1 q hq) h hs'))
      by_cases h01 : inM.testBit t0.val = true ∧ inM.testBit t1.val = true
      · simp only [h01.1, h01.2, Bool.and_self, ↓reduceIte] at hchk
        exact ih inM outM (addEdge32 adj t2.val t3.val) hagree
          (mkEdge (fun a b c d => h4not ⟨a, b, c, d⟩) h01.1 h01.2) hchk
      · have hb01 : (inM.testBit t0.val && inM.testBit t1.val) = false := by
          cases h0 : inM.testBit t0.val <;> cases h1 : inM.testBit t1.val <;> simp_all
        simp only [hb01, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases h02 : inM.testBit t0.val = true ∧ inM.testBit t2.val = true
        · simp only [h02.1, h02.2, Bool.and_self, ↓reduceIte] at hchk
          exact ih inM outM (addEdge32 adj t1.val t3.val) hagree
            (mkEdge (fun a c b d => h4not ⟨a, b, c, d⟩) h02.1 h02.2) hchk
        · have hb02 : (inM.testBit t0.val && inM.testBit t2.val) = false := by
            cases h0 : inM.testBit t0.val <;> cases h2 : inM.testBit t2.val <;> simp_all
          simp only [hb02, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases h03 : inM.testBit t0.val = true ∧ inM.testBit t3.val = true
          · simp only [h03.1, h03.2, Bool.and_self, ↓reduceIte] at hchk
            exact ih inM outM (addEdge32 adj t1.val t2.val) hagree
              (mkEdge (fun a d b c => h4not ⟨a, b, c, d⟩) h03.1 h03.2) hchk
          · have hb03 : (inM.testBit t0.val && inM.testBit t3.val) = false := by
              cases h0 : inM.testBit t0.val <;> cases h3 : inM.testBit t3.val <;> simp_all
            simp only [hb03, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases h12 : inM.testBit t1.val = true ∧ inM.testBit t2.val = true
            · simp only [h12.1, h12.2, Bool.and_self, ↓reduceIte] at hchk
              exact ih inM outM (addEdge32 adj t0.val t3.val) hagree
                (mkEdge (fun b c a d => h4not ⟨a, b, c, d⟩) h12.1 h12.2) hchk
            · have hb12 : (inM.testBit t1.val && inM.testBit t2.val) = false := by
                cases h1 : inM.testBit t1.val <;> cases h2 : inM.testBit t2.val <;> simp_all
              simp only [hb12, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases h13 : inM.testBit t1.val = true ∧ inM.testBit t3.val = true
              · simp only [h13.1, h13.2, Bool.and_self, ↓reduceIte] at hchk
                exact ih inM outM (addEdge32 adj t0.val t2.val) hagree
                  (mkEdge (fun b d a c => h4not ⟨a, b, c, d⟩) h13.1 h13.2) hchk
              · have hb13 : (inM.testBit t1.val && inM.testBit t3.val) = false := by
                  cases h1 : inM.testBit t1.val <;> cases h3 : inM.testBit t3.val <;> simp_all
                simp only [hb13, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases h23 : inM.testBit t2.val = true ∧ inM.testBit t3.val = true
                · simp only [h23.1, h23.2, Bool.and_self, ↓reduceIte] at hchk
                  exact ih inM outM (addEdge32 adj t0.val t1.val) hagree
                    (mkEdge (fun c d a b => h4not ⟨a, b, c, d⟩) h23.1 h23.2) hchk
                · have hb23 : (inM.testBit t2.val && inM.testBit t3.val) = false := by
                    cases h2 : inM.testBit t2.val <;> cases h3 : inM.testBit t3.val <;> simp_all
                  simp only [hb23, Bool.false_eq_true, ↓reduceIte] at hchk
  | branch v tIn tOut ihIn ihOut =>
    intro inM outM adj hagree hs hchk
    unfold checkRefute32 at hchk
    by_cases hv : v < 32
    · simp only [hv, ↓reduceIte, Bool.and_eq_true] at hchk
      cases hOv : O ⟨v, hv⟩
      · exact ihOut inM (outM ||| (1 <<< v)) adj (masksAgree32_or_out hagree hOv) hs hchk.2
      · exact ihIn (inM ||| (1 <<< v)) (outM ||| adj.getD v 0) adj (masksAgree32_or_in_adj hagree hs hOv) hs hchk.1
    · simp only [hv, ↓reduceIte] at hchk; cases hchk

/-- Generic checker verifying that a 32-vertex odd-coset adjacency table `adj` is sound
for a fixed even-coset mask `eMask` inside a 64-element group `G64` with coset encodings `encE`, `encO`. -/
def checkAdj32 (G64 : FinGroup 64) (encE encO : Fin 32 → Fin 64)
    (eMask : Nat) (adj : List Nat) : Bool :=
  (adj.length == 32) &&
  (List.finRange 32).all fun u =>
    (List.finRange 32).all fun v =>
      if (adj.getD u.val 0).testBit v.val then
        (List.finRange 64).any fun a =>
          (List.finRange 64).any fun g =>
            let t0 := a
            let t1 := G64.mul t0 g
            let t2 := G64.mul t1 g
            let t3 := G64.mul t2 g
            (t0 != t1) && (t0 != t2) && (t0 != t3) &&
            (t1 != t2) && (t1 != t3) && (t2 != t3) &&
            -- Either (t0, t2) in E & {t1, t3} = {u, v} OR (t1, t3) in E & {t0, t2} = {u, v}
            -- Check generally: each ti is either encO u, encO v, or encE w with eMask.testBit w!
            [t0, t1, t2, t3].all fun t =>
              (t == encO u) || (t == encO v) ||
              (List.finRange 32).any (fun w => (t == encE w) && eMask.testBit w.val)
      else true

/-- Fast witness-assisted adjacency checker: each edge `(u, v)` in `adj` is justified by an explicit
`(a, g)` generating a distinct 4-AP in `G64` whose 4 elements lie in `encE(eMask) ∪ {encO u, encO v}`!
O(1) per edge — thousands of times faster than brute-force `any a, any g` in kernel `by decide`! -/
def checkEdgeWit32 (G64 : FinGroup 64) (encE encO : Fin 32 → Fin 64)
    (eMask : Nat) (u v : Fin 32) (a g : Nat) : Bool :=
  match checkDistinctAP G64 a g with
  | some (t0, t1, t2, t3) =>
    let okElem (t : Fin 64) : Bool :=
      (t == encO u) || (t == encO v) ||
      (List.finRange 32).any (fun w => (t == encE w) && eMask.testBit w.val)
    okElem t0 && okElem t1 && okElem t2 && okElem t3
  | none => false

/-- O(1)-per-edge adjacency verification using explicit witness triples `(u, v, a, g, w1, w2)`:
even faster (zero inner loop over `Fin 32`!) because the two `E`-elements `w1, w2` are given explicitly! -/
def checkAdjWitList32 (G64 : FinGroup 64) (encE encO : Fin 32 → Fin 64)
    (eMask : Nat) (wits : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  wits.all fun (u, v, a, g, w1, w2) =>
    if hu : u < 32 then
      if hv : v < 32 then
        if hw1 : w1 < 32 then
          if hw2 : w2 < 32 then
            eMask.testBit w1 && eMask.testBit w2 &&
            match checkDistinctAP G64 a g with
            | some (t0, t1, t2, t3) =>
              let e1 := encE ⟨w1, hw1⟩
              let e2 := encE ⟨w2, hw2⟩
              let o1 := encO ⟨u, hu⟩
              let o2 := encO ⟨v, hv⟩
              let ok (t : Fin 64) : Bool := (t == e1) || (t == e2) || (t == o1) || (t == o2)
              ok t0 && ok t1 && ok t2 && ok t3
            | none => false
          else false
        else false
      else false
    else false

def buildAdjFromWits32 (wits : List (Nat × Nat × Nat × Nat × Nat × Nat)) : List Nat :=
  wits.foldl (fun acc (u, v, _, _, _, _) => addEdge32 acc u v) (List.replicate 32 0)

theorem buildAdjFromWits32_sound (G64 : FinGroup 64) (encE encO : Fin 32 → Fin 64)
    (E O : Fin 32 → Bool) (S : Fin 64 → Bool)
    (hE : ∀ w : Fin 32, S (encE w) = E w)
    (hO : ∀ u : Fin 32, S (encO u) = O u)
    (hfree : G64.AP4Free S)
    (wits : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (hchk : checkAdjWitList32 G64 encE encO (maskN E) wits = true) :
    AdjSound32 O (buildAdjFromWits32 wits) := by
  have hstep : ∀ (ws : List (Nat × Nat × Nat × Nat × Nat × Nat)) (acc : List Nat),
      AdjSound32 O acc →
      checkAdjWitList32 G64 encE encO (maskN E) ws = true →
      AdjSound32 O (ws.foldl (fun a (u, v, _, _, _, _) => addEdge32 a u v) acc) := by
    intro ws
    induction ws with
    | nil => intro acc hacc _; exact hacc
    | cons item rest ih =>
      intro acc hacc hch
      rcases item with ⟨u, v, a, g, w1, w2⟩
      unfold checkAdjWitList32 at hch
      simp only [List.all_cons, Bool.and_eq_true] at hch
      obtain ⟨hcur, hrest⟩ := hch
      have hEdge : AdjSound32 O (addEdge32 acc u v) := by
        split at hcur
        · split at hcur
          · split at hcur
            · split at hcur
              · rename_i hu hv hw1 hw2
                rw [Bool.and_eq_true, Bool.and_eq_true] at hcur
                obtain ⟨⟨hbw1, hbw2⟩, hmatch⟩ := hcur
                cases hAP : checkDistinctAP G64 a g with
                | none => rw [hAP] at hmatch; cases hmatch
                | some quad =>
                  rcases quad with ⟨t0, t1, t2, t3⟩
                  rw [hAP] at hmatch
                  dsimp only at hmatch
                  have hspec := checkDistinctAP_spec G64 a g hAP
                  obtain ⟨ht1, ht2, ht3, d01, d02, d03, d12, d13, d23⟩ := hspec
                  rw [maskN_bit E ⟨w1, hw1⟩] at hbw1
                  rw [maskN_bit E ⟨w2, hw2⟩] at hbw2
                  have hSw1 : S (encE ⟨w1, hw1⟩) = true := by rw [hE]; exact hbw1
                  have hSw2 : S (encE ⟨w2, hw2⟩) = true := by rw [hE]; exact hbw2
                  have hnotBoth : ¬ (O ⟨u, hu⟩ = true ∧ O ⟨v, hv⟩ = true) := by
                    intro ⟨hOu, hOv⟩
                    have hSu : S (encO ⟨u, hu⟩) = true := by rw [hO]; exact hOu
                    have hSv : S (encO ⟨v, hv⟩) = true := by rw [hO]; exact hOv
                    simp only [Bool.and_eq_true] at hmatch
                    have hmemS : ∀ t : Fin 64,
                        ((t == encE ⟨w1, hw1⟩) || (t == encE ⟨w2, hw2⟩) ||
                         (t == encO ⟨u, hu⟩) || (t == encO ⟨v, hv⟩)) = true → S t = true := by
                      intro t ht
                      simp only [Bool.or_eq_true, beq_iff_eq] at ht
                      rcases ht with ((rfl | rfl) | rfl) | rfl
                      · exact hSw1
                      · exact hSw2
                      · exact hSu
                      · exact hSv
                    apply hfree
                    refine ⟨t0, ⟨g, by
                      unfold checkDistinctAP at hAP
                      split at hAP
                      · split at hAP; assumption; cases hAP
                      · cases hAP⟩,
                      hmemS t0 hmatch.1.1.1,
                      by rw [← ht1]; exact hmemS t1 hmatch.1.1.2,
                      by rw [← ht1, ← ht2]; exact hmemS t2 hmatch.1.2,
                      by rw [← ht1, ← ht2, ← ht3]; exact hmemS t3 hmatch.2,
                      by rw [← ht1]; exact d01,
                      by rw [← ht1, ← ht2]; exact d02,
                      by rw [← ht1, ← ht2, ← ht3]; exact d03,
                      by rw [← ht1, ← ht2]; exact d12,
                      by rw [← ht1, ← ht2, ← ht3]; exact d13,
                      by rw [← ht1, ← ht2, ← ht3]; exact d23⟩
                  exact addEdge32_sound O acc hacc
                    (fun hOu => by cases h : O ⟨v, hv⟩; rfl; exact absurd ⟨hOu, h⟩ hnotBoth)
                    (fun hOv => by cases h : O ⟨u, hu⟩; rfl; exact absurd ⟨h, hOv⟩ hnotBoth)
              · cases hcur
            · cases hcur
          · cases hcur
        · cases hcur
      exact ih (addEdge32 acc u v) hEdge hrest
  have hinit : AdjSound32 O (List.replicate 32 0) := by
    intro u v hbit _
    have hget : ∀ k, (List.replicate 32 0).getD k 0 = 0 := by
      intro k
      by_cases hk : k < 32
      · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hk]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hk]
    rw [hget u.val] at hbit
    simp at hbit
  exact hstep wits (List.replicate 32 0) hinit hchk

end Order64TreeEngine
