/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

A memory-safe enumerator for the finite table maxCard 3 n = r3ClaimAt n.
Subsets of {0,...,n-1} (mapped to {1,...,n}) are Nat bitmasks. A recursive
search with pruning builds a 3-AP-free set of a given size, adding points
in increasing order and rejecting any point that completes a 3-AP as the
largest term. The search is proved sound once: a `false` answer implies
every subset of that size has a 3-AP. Kernel `decide` is used only on the
resulting Bool, never `native_decide`. No `sorry`.

Round 8: the previous `powersetCard` sweep in GrokCor54 exhausted memory
at n = 16. This file is a later wave and targets n ≥ 16.
-/
import Mathlib
import GrokCor54

open FV142B GrokCor54

namespace GrokMaxCardEnum

/-! ### Bitmask search -/

/-- `addingCreates s pos` if `{pos}` completes a 3-AP with two smaller bits of `s`. -/
def addingCreates (s pos : ℕ) : Bool :=
  let rec go : ℕ → Bool
    | 0 => false
    | d + 1 =>
        if 2 * (d + 1) ≤ pos then
          (s.testBit (pos - 2 * (d + 1)) && s.testBit (pos - (d + 1))) || go d
        else
          go d
  go (pos / 2)

/-- Structural-fuel search. `fuel` bounds the remaining window `n - pos`.
Well-founded `termination_by` does not reduce under kernel `decide`, so the
recursor is structural on `fuel`. -/
def searchGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _pos, need, _s => need == 0
  | fuel + 1, pos, need, s =>
    if need = 0 then true
    else if n ≤ pos then false
    else if n - pos < need then false
    else
      let take : Bool :=
        if addingCreates s pos then false
        else searchGo n fuel (pos + 1) (need - 1) (s ||| (1 <<< pos))
      take || searchGo n fuel (pos + 1) need s

/-- Search for a 3-AP-free subset of `{pos,...,n-1}` of size `need`, already
holding an AP-free mask `s` supported on `{0,...,pos-1}`. -/
def search (n pos need s : ℕ) : Bool :=
  searchGo n (n - pos) pos need s

/-- True iff `{0,...,n-1}` contains a 3-AP-free subset of size `need`. -/
def existsFree (n need : ℕ) : Bool := search n 0 need 0

/-- Bits of `s` in `{0,...,n-1}`. -/
def bits (s n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => s.testBit i = true

lemma mem_bits {s n i : ℕ} : i ∈ bits s n ↔ i < n ∧ s.testBit i = true := by
  simp [bits]

lemma testBit_one_shift (pos i : ℕ) : (1 <<< pos).testBit i = true ↔ i = pos := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [decide_eq_true_iff, eq_comm]

lemma bits_or_shift (s pos n : ℕ) (hp : pos < n) :
    bits (s ||| (1 <<< pos)) n = insert pos (bits s n) := by
  ext i
  constructor
  · intro h
    rcases mem_bits.1 h with ⟨hin, hbit⟩
    have hbit' : s.testBit i = true ∨ (1 <<< pos).testBit i = true := by
      simpa [Nat.testBit_or, Bool.or_eq_true] using hbit
    rcases hbit' with hs | hpbit
    · exact Finset.mem_insert_of_mem (mem_bits.2 ⟨hin, hs⟩)
    · have : i = pos := (testBit_one_shift pos i).1 hpbit
      exact this ▸ Finset.mem_insert_self _ _
  · intro h
    by_cases hi : i = pos
    · refine mem_bits.2 ⟨?_, ?_⟩
      · simpa [hi] using hp
      · have hbit : (1 <<< pos).testBit i = true :=
          (testBit_one_shift pos i).2 hi
        simpa [Nat.testBit_or, hbit]
    · have hiA : i ∈ bits s n := (Finset.mem_insert.1 h).resolve_left hi
      rcases mem_bits.1 hiA with ⟨hin, hs⟩
      refine mem_bits.2 ⟨hin, ?_⟩
      simp [Nat.testBit_or, hs]

lemma bits_zero (n : ℕ) : bits 0 n = ∅ := by
  ext i
  simp [mem_bits]

/-- Support invariant: `s` has no bit at or above `pos`. -/
def supported (s pos : ℕ) : Prop := ∀ i, pos ≤ i → s.testBit i = false

lemma supported_zero (pos : ℕ) : supported 0 pos := by
  intro i _; simp

lemma supported_skip {s pos : ℕ} (h : supported s pos) : supported s (pos + 1) := by
  intro i hi
  exact h i (Nat.le_trans (Nat.le_succ pos) hi)

lemma supported_take {s pos : ℕ} (h : supported s pos) :
    supported (s ||| (1 <<< pos)) (pos + 1) := by
  intro i hi
  have hi' : pos < i := Nat.lt_of_succ_le hi
  have hnot : (1 <<< pos).testBit i = false := by
    have : (1 <<< pos).testBit i = true → False := by
      intro hbit
      exact hi'.ne ((testBit_one_shift pos i).1 hbit).symm
    cases hbit : (1 <<< pos).testBit i with
    | false => rfl
    | true => exact (this hbit).elim
  have hs : s.testBit i = false := h i (le_of_lt hi')
  simp [Nat.testBit_or, hs, hnot]

lemma bits_supported {s pos n : ℕ} (h : supported s pos) (hp : pos ≤ n) :
    bits s n = bits s pos := by
  ext i
  simp only [mem_bits]
  constructor
  · intro ⟨hin, hbit⟩
    refine ⟨?_, hbit⟩
    by_contra hge
    have := h i (Nat.le_of_not_gt hge)
    exact Bool.noConfusion (this.symm.trans hbit)
  · intro ⟨hip, hbit⟩
    exact ⟨lt_of_lt_of_le hip hp, hbit⟩

/-! ### `addingCreates` characterization -/

lemma k_le_halve (k pos : ℕ) : k ≤ pos / 2 ↔ 2 * k ≤ pos := by
  rw [Nat.le_div_iff_mul_le (by decide : (0 : ℕ) < 2), mul_comm]

lemma go_iff (s pos : ℕ) :
    ∀ d, addingCreates.go s pos d = true ↔
      ∃ k, 0 < k ∧ k ≤ d ∧ 2 * k ≤ pos ∧
        s.testBit (pos - 2 * k) = true ∧ s.testBit (pos - k) = true := by
  intro d
  induction d with
  | zero =>
      simp [addingCreates.go]
  | succ d ih =>
      unfold addingCreates.go
      split_ifs with h2
      · simp only [Bool.or_eq_true, ih]
        constructor
        · rintro (h | ⟨k, hk0, hk, hk2, hb1, hb2⟩)
          · exact ⟨d + 1, Nat.succ_pos d, le_rfl, h2, by
              simpa [Bool.and_eq_true] using h⟩
          · exact ⟨k, hk0, Nat.le_succ_of_le hk, hk2, hb1, hb2⟩
        · rintro ⟨k, hk0, hk, hk2, hb1, hb2⟩
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact Or.inl (by simp [hb1, hb2])
          · exact Or.inr ⟨k, hk0, Nat.lt_succ_iff.mp hlt, hk2, hb1, hb2⟩
      · have hk_ne : ∀ k, 2 * k ≤ pos → k ≠ d + 1 := by
          intro k hk2 hk
          subst hk
          exact h2 hk2
        simp only [ih]
        constructor
        · rintro ⟨k, hk0, hk, hk2, hb1, hb2⟩
          exact ⟨k, hk0, Nat.le_succ_of_le hk, hk2, hb1, hb2⟩
        · rintro ⟨k, hk0, hk, hk2, hb1, hb2⟩
          exact ⟨k, hk0, Nat.lt_succ_iff.mp (lt_of_le_of_ne hk (hk_ne k hk2)),
            hk2, hb1, hb2⟩

lemma addingCreates_iff (s pos : ℕ) :
    addingCreates s pos = true ↔
      ∃ d, 0 < d ∧ 2 * d ≤ pos ∧
        s.testBit (pos - 2 * d) = true ∧ s.testBit (pos - d) = true := by
  unfold addingCreates
  rw [go_iff]
  constructor
  · rintro ⟨k, hk0, _, hk2, hb1, hb2⟩
    exact ⟨k, hk0, hk2, hb1, hb2⟩
  · rintro ⟨k, hk0, hk2, hb1, hb2⟩
    exact ⟨k, hk0, (k_le_halve k pos).2 hk2, hk2, hb1, hb2⟩

/-! ### 3-APs after inserting the next point -/

lemma has3APFin_insert {A : Finset ℕ} {pos : ℕ} (hA : ∀ x ∈ A, x < pos) :
    Has3APFin (insert pos A) ↔
      Has3APFin A ∨
        ∃ d, 0 < d ∧ 2 * d ≤ pos ∧ pos - 2 * d ∈ A ∧ pos - d ∈ A := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, c, hc, heq⟩
    have memA : ∀ x, x ∈ insert pos A → x = pos ∨ x ∈ A := by
      intro x hx; simpa [or_comm] using Finset.mem_insert.1 hx
    rcases memA c hc with hc_eq | hcA
    · -- c = pos, so a + pos = 2 * b
      have haA : a ∈ A := by
        rcases memA a ha with ha_eq | h
        · -- a = pos = c ⇒ a = b
          omega
        · exact h
      have hbA : b ∈ A := by
        rcases memA b hb with hb_eq | h
        · -- b = pos = c ⇒ a = pos, not a < b
          omega
        · exact h
      have hbpos : b < pos := hA b hbA
      refine Or.inr ⟨pos - b, Nat.sub_pos_of_lt hbpos, ?_, ?_, ?_⟩
      · have : 2 * (pos - b) = pos - a := by omega
        omega
      · have : pos - 2 * (pos - b) = a := by omega
        simpa [this]
      · have : pos - (pos - b) = b := Nat.sub_sub_self (le_of_lt hbpos)
        simpa [this]
    · -- c ∈ A, so c < pos
      have hcpos : c < pos := hA c hcA
      rcases memA b hb with hb_eq | hbA
      · -- b = pos, a + c = 2 * pos, a < pos, c < pos, impossible
        have haA : a ∈ A := by
          rcases memA a ha with ha_eq | h
          · omega  -- a = b = pos, not a < b
          · exact h
        have : a < pos := hA a haA
        omega
      · have haA : a ∈ A := by
          rcases memA a ha with ha_eq | h
          · have : b < pos := hA b hbA
            omega  -- a = pos > b
          · exact h
        exact Or.inl ⟨a, haA, b, hbA, hab, c, hcA, heq⟩
  · rintro (h | ⟨d, hd0, hd2, ha, hb⟩)
    · rcases h with ⟨a, ha, b, hb, hab, c, hc, heq⟩
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, hab,
        c, Finset.mem_insert_of_mem hc, heq⟩
    · refine ⟨pos - 2 * d, Finset.mem_insert_of_mem ha, pos - d,
        Finset.mem_insert_of_mem hb, ?_, pos, Finset.mem_insert_self _ _, ?_⟩
      · have : 0 < d := hd0
        omega
      · omega

lemma has3APFin_bits_take {s pos n : ℕ} (hp : pos < n) (hs : supported s pos) :
    Has3APFin (bits (s ||| (1 <<< pos)) n) ↔
      Has3APFin (bits s n) ∨ addingCreates s pos = true := by
  have hbits := bits_supported hs (le_of_lt hp)
  rw [bits_or_shift _ _ _ hp, hbits, addingCreates_iff, has3APFin_insert]
  · constructor
    · rintro (h | ⟨d, hd0, hd2, h1, h2⟩)
      · exact Or.inl (hbits ▸ h)
      · have ⟨_, hb1⟩ := mem_bits.1 h1
        have ⟨_, hb2⟩ := mem_bits.1 h2
        exact Or.inr ⟨d, hd0, hd2, hb1, hb2⟩
    · rintro (h | ⟨d, hd0, hd2, hb1, hb2⟩)
      · exact Or.inl (hbits.symm ▸ h)
      · refine Or.inr ⟨d, hd0, hd2, ?_, ?_⟩
        · exact mem_bits.2 ⟨by omega, hb1⟩
        · exact mem_bits.2 ⟨by omega, hb2⟩
  · intro x hx
    exact (mem_bits.1 hx).1

/-! ### Completeness of the search -/

lemma not_has3APFin_subset {A B : Finset ℕ} (h : ¬ Has3APFin (A ∪ B)) :
    ¬ Has3APFin A := by
  intro hA
  rcases hA with ⟨a, ha, b, hb, hab, c, hc, heq⟩
  exact h ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, hab,
    c, Finset.mem_union_left _ hc, heq⟩

lemma search_complete (n : ℕ) :
    ∀ pos need s (A B : Finset ℕ),
      supported s pos →
      A = bits s n →
      B ⊆ Finset.range n \ Finset.range pos →
      B.card = need →
      ¬ Has3APFin (A ∪ B) →
      search n pos need s = true := by
  intro pos
  induction hn : n - pos generalizing pos with
  | zero =>
      intro need s A B hs hA hBsub hcard hAP
      have hnpos : n ≤ pos := Nat.le_of_sub_eq_zero hn
      have Bempty : B = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' := Finset.mem_sdiff.1 (hBsub hx)
          have hxlt : x < n := Finset.mem_range.1 hx'.1
          have hxge : pos ≤ x := by
            simpa [Finset.mem_range, not_lt] using hx'.2
          omega
        · intro hx
          cases hx
      subst Bempty
      have : need = 0 := by simpa using hcard.symm
      simp [search, searchGo, hn, this]
  | succ m ih =>
      intro need s A B hs hA hBsub hcard hAP
      have hpos : pos < n := by
        have : n - pos = m + 1 := hn
        omega
      have hrem : n - (pos + 1) = m := by omega
      by_cases hneed : need = 0
      · rw [search, hn]; simp [searchGo, hneed]
      · have hle : need ≤ n - pos := by
          have hcardB : B.card ≤ (Finset.range n \ Finset.range pos).card :=
            Finset.card_le_card hBsub
          have hcs : (Finset.range n \ Finset.range pos).card = n - pos := by
            have hsubr : Finset.range pos ⊆ Finset.range n := by
              intro x hx
              exact Finset.mem_range.2
                (lt_of_lt_of_le (Finset.mem_range.1 hx) (le_of_lt hpos))
            rw [Finset.card_sdiff]
            have hinter : Finset.range pos ∩ Finset.range n = Finset.range pos :=
              Finset.inter_eq_left.2 hsubr
            simp [hinter, Finset.card_range]
          omega
        have hsearch :
            search n pos need s =
              ((if addingCreates s pos then false
                else search n (pos + 1) (need - 1) (s ||| (1 <<< pos))) ||
                search n (pos + 1) need s) := by
          unfold search
          rw [hn]
          simp only [searchGo, hneed, ↓reduceIte]
          have hnpos : ¬ n ≤ pos := not_le_of_gt hpos
          have hnneed : ¬ n - pos < need := Nat.not_lt.2 hle
          simp only [hnpos, hnneed, ↓reduceIte]
          simp [search, hrem]
        rw [hsearch]
        by_cases hmem : pos ∈ B
        · -- take pos
          have hcreate : addingCreates s pos = false := by
            by_contra htrue
            have hbit : addingCreates s pos = true := by
              simpa [Bool.not_eq_false] using htrue
            have : Has3APFin (bits (s ||| (1 <<< pos)) n) :=
              (has3APFin_bits_take hpos hs).2 (Or.inr hbit)
            have hsubset : bits (s ||| (1 <<< pos)) n ⊆ A ∪ B := by
              rw [bits_or_shift _ _ _ hpos, hA]
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact Finset.mem_union_right _ hmem
              · exact Finset.mem_union_left _ hx
            rcases this with ⟨a, ha, b, hb, hab, c, hc, heq⟩
            exact hAP ⟨a, hsubset ha, b, hsubset hb, hab, c, hsubset hc, heq⟩
          have hA' : insert pos A = bits (s ||| (1 <<< pos)) n := by
            rw [bits_or_shift _ _ _ hpos, hA]
          have hB' : B.erase pos ⊆ Finset.range n \ Finset.range (pos + 1) := by
            intro x hx
            have hxne := (Finset.mem_erase.1 hx).1
            have hxB := (Finset.mem_erase.1 hx).2
            have hx' := Finset.mem_sdiff.1 (hBsub hxB)
            refine Finset.mem_sdiff.2 ⟨hx'.1, ?_⟩
            simp only [Finset.mem_range, not_lt] at hx' ⊢
            have : pos ≤ x := Nat.le_of_not_gt (by simpa using hx'.2)
            exact Nat.succ_le_of_lt (lt_of_le_of_ne this (Ne.symm hxne))
          have hcard' : (B.erase pos).card = need - 1 := by
            rw [Finset.card_erase_of_mem hmem, hcard]
          have hAP' : ¬ Has3APFin (insert pos A ∪ B.erase pos) := by
            have : insert pos A ∪ B.erase pos = A ∪ B := by
              ext x
              constructor
              · intro hx
                rcases Finset.mem_union.mp hx with hL | hR
                · rcases Finset.mem_insert.mp hL with hxpos | hA'
                  · subst hxpos
                    exact Finset.mem_union_right _ hmem
                  · exact Finset.mem_union_left _ hA'
                · exact Finset.mem_union_right _ (Finset.mem_erase.mp hR).2
              · intro hx
                rcases Finset.mem_union.mp hx with hA' | hB
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hA')
                · by_cases hxpos : x = pos
                  · subst hxpos
                    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxpos, hB⟩)
            simpa [this]
          have htake :=
            ih (pos + 1) hrem (need - 1) (s ||| (1 <<< pos)) (insert pos A) (B.erase pos)
              (supported_take hs) hA' hB' hcard' hAP'
          simp [hcreate, htake]
        · -- skip pos
          have hB' : B ⊆ Finset.range n \ Finset.range (pos + 1) := by
            intro x hx
            have hx' := Finset.mem_sdiff.1 (hBsub hx)
            refine Finset.mem_sdiff.2 ⟨hx'.1, ?_⟩
            simp only [Finset.mem_range, not_lt] at hx' ⊢
            have hxge : pos ≤ x := Nat.le_of_not_gt (by simpa using hx'.2)
            have hxne : x ≠ pos := by
              intro h
              exact hmem (h ▸ hx)
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hxge hxne.symm)
          have hskip :=
            ih (pos + 1) hrem need s A B (supported_skip hs) hA hB' hcard hAP
          simp [hskip]

lemma existsFree_complete {n need : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.range n) (hcard : T.card = need) (hfree : ¬ Has3APFin T) :
    existsFree n need = true := by
  simpa [existsFree, bits_zero] using
    search_complete n 0 need 0 ∅ T (supported_zero 0) (bits_zero n).symm
      (by simpa) hcard (by simpa)

lemma existsFree_false {n need : ℕ} {T : Finset ℕ}
    (h : existsFree n need = false)
    (hT : T ⊆ Finset.range n) (hcard : T.card = need) : Has3APFin T := by
  by_contra hf
  exact Bool.noConfusion ((existsFree_complete hT hcard hf).symm.trans h)

/-! ### Shift between `{0,...,n-1}` and `{1,...,n}` -/

def up (A : Finset ℕ) : Finset ℕ :=
  A.map ⟨(· + 1), add_left_injective 1⟩

def down (T : Finset ℕ) : Finset ℕ :=
  T.image (· - 1)

lemma up_subset_Icc {A : Finset ℕ} {n : ℕ} (h : A ⊆ Finset.range n) :
    up A ⊆ Finset.Icc 1 n := by
  intro x hx
  rcases Finset.mem_map.1 hx with ⟨i, hi, rfl⟩
  have : i < n := Finset.mem_range.1 (h hi)
  exact Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt this⟩

lemma down_subset {T : Finset ℕ} {n : ℕ} (h : T ⊆ Finset.Icc 1 n) :
    down T ⊆ Finset.range n := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have h1 := (Finset.mem_Icc.1 (h hj)).1
  have h2 := (Finset.mem_Icc.1 (h hj)).2
  exact Finset.mem_range.2 (Nat.lt_of_succ_le (by
    change (j - 1 + 1) ≤ n
    rw [Nat.sub_add_cancel h1]
    exact h2))

lemma down_card {T : Finset ℕ} {n : ℕ} (h : T ⊆ Finset.Icc 1 n) :
    (down T).card = T.card := by
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb heq
  have ha1 : 1 ≤ a := (Finset.mem_Icc.1 (h ha)).1
  have hb1 : 1 ≤ b := (Finset.mem_Icc.1 (h hb)).1
  calc
    a = a - 1 + 1 := (Nat.sub_add_cancel ha1).symm
    _ = b - 1 + 1 := congrArg (· + 1) heq
    _ = b := Nat.sub_add_cancel hb1

lemma has3APFin_up {A : Finset ℕ} : Has3APFin (up A) ↔ Has3APFin A := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, c, hc, heq⟩
    rcases Finset.mem_map.1 ha with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_map.1 hb with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_map.1 hc with ⟨c0, hc0, rfl⟩
    refine ⟨a0, ha0, b0, hb0, Nat.succ_lt_succ_iff.mp hab, c0, hc0, ?_⟩
    have hsum : a0 + 1 + (c0 + 1) = 2 * (b0 + 1) := heq
    have hL : a0 + 1 + (c0 + 1) = a0 + c0 + 2 := by omega
    have hR : 2 * (b0 + 1) = 2 * b0 + 2 := by omega
    have h2 : a0 + c0 + 2 = 2 * b0 + 2 := hL.symm.trans (hsum.trans hR)
    omega
  · rintro ⟨a, ha, b, hb, hab, c, hc, heq⟩
    refine ⟨a + 1, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      b + 1, Finset.mem_map.mpr ⟨b, hb, rfl⟩, Nat.succ_lt_succ hab,
      c + 1, Finset.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
    have hL : a + 1 + (c + 1) = a + c + 2 := by omega
    have hR : 2 * (b + 1) = 2 * b + 2 := by omega
    exact hL.trans ((congrArg (· + 2) heq).trans hR.symm)

lemma up_down {T : Finset ℕ} {n : ℕ} (h : T ⊆ Finset.Icc 1 n) : up (down T) = T := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 (h hk)).1
    simpa [Nat.sub_add_cancel hk1]
  · intro hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 (h hi)).1
    refine Finset.mem_map.mpr ⟨i - 1, ?_, Nat.sub_add_cancel hi1⟩
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

lemma has3APFin_down {T : Finset ℕ} {n : ℕ} (h : T ⊆ Finset.Icc 1 n) :
    Has3APFin (down T) ↔ Has3APFin T := by
  rw [← has3APFin_up (A := down T), up_down h]

lemma existsFree_false_hub {n need : ℕ} (h : existsFree n need = false) :
    ∀ T ∈ (Finset.Icc 1 n).powersetCard need, Has3APFin T := by
  intro T hT
  have hmem := Finset.mem_powersetCard.1 hT
  have hsub : T ⊆ Finset.Icc 1 n := hmem.1
  have hcard : T.card = need := hmem.2
  exact (has3APFin_down hsub).1
    (existsFree_false h (down_subset hsub) (by rw [down_card hsub, hcard]))

/-- `maxCard 3 N = t` from a free witness of size `t` and a failed search at size `t+1`. -/
theorem maxCard3_eq_of_enum {N t : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ Has3APFin S) (hcard : S.card = t)
    (henum : existsFree N (t + 1) = false) :
    maxCard 3 N = t :=
  maxCard3_eq S hS hfree hcard (existsFree_false_hub henum)

#print axioms maxCard3_eq_of_enum

end GrokMaxCardEnum
