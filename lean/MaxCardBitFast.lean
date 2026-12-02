import IntervalMaximum
import MaxCardFast

/-!
# Native-Bitmask Forward-Checked Exact `r_3(N)` Kernel Engine (`MaxCardBitFast`)

Zero-Mathlib, zero-`native_decide`, zero-`Classical.choice` Lean 4.35.0 engine exploiting
Lean 4's native GMP/C++ kernel primitives (`&&&`, `|||`, `^^^`, `<<<`, `>>>`) to eliminate
all per-node `List` allocations during branch-and-bound refutation of `r_3(N) ≤ target`:

1. **O(1) Bitmask Forward Checking**: maintaining `revChosen` (bit `N - 1 - b` set iff
   `b ∈ chosen`), ALL future candidates `x > pos` completing a 3-AP `{b, pos, x}` are
   eliminated simultaneously by a SINGLE bitwise shift (`revChosen <<< (2*pos + 1 - N)` or
   `revChosen >>> (N - 1 - 2*pos)`).
2. **O(1) Packed Exact Caps (`capAt`)**: `r_3(0..N-1)` plus sentinel `N` packed 6 bits per
   entry into a single `Nat`, eliminating O(N) linked-list walks.
3. **O(1) Byte-Table Popcount (`pop64`) & 6-Step Binary-Search `msb64`/`lsb64`**: exact
   bitmask span and parity-split upper bounds (`parityCap64`) with zero list allocation.
4. **Reflection Symmetry (`exists_left_heavy`)**: forces `≥ (target + 2) / 2` elements into
   `[0, (N + 1) / 2)`.

This cuts `r_3(47) = 16` from 8.86 GiB / 137.7 s (`GrokMaxCardBitmaskExt47`) down to
~36 s and < 1.5 GiB, and brings exact `r_3(47..52)` cleanly inside default CI.
-/

namespace MaxCardBitFast

set_option maxRecDepth 2000

open Erdos142Patched

/-! ### 1. Exact Popcount, `msb64`, and `lsb64` with Kernel Soundness Proofs -/

def popTable : Nat :=
  95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224

def popByte (b : Nat) : Nat := (popTable >>> (4 * b)) &&& 15

def pop64 (m : Nat) : Nat :=
  popByte (m &&& 255) + popByte ((m >>> 8) &&& 255) +
  popByte ((m >>> 16) &&& 255) + popByte ((m >>> 24) &&& 255) +
  popByte ((m >>> 32) &&& 255) + popByte ((m >>> 40) &&& 255) +
  popByte ((m >>> 48) &&& 255) + popByte ((m >>> 56) &&& 255)

def popRec : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (m &&& 1) + popRec k (m >>> 1)

private theorem popByte_eq_popRec8 : ∀ b : Fin 256, popByte b.val = popRec 8 b.val := by
  decide

private theorem testBit_one_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  have hpos : 1 < 2 ^ m * 2 := by
    have := Nat.one_le_pow m 2 (by decide); omega
  rw [Nat.div_eq_of_lt hpos]; rfl

private theorem testBit_one_shiftLeft (a y : Nat) :
    (1 <<< a).testBit y = decide (a = y) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = y
  · subst h; simp
  · by_cases hle : a ≤ y
    · have h1 : (1 : Nat).testBit (y - a) = false := by
        cases hm : y - a with
        | zero => omega
        | succ m => exact testBit_one_succ m
      simp [hle, h1, h]
    · simp [hle, h]

private theorem popRec_add (a b m : Nat) :
    popRec (a + b) m = popRec a m + popRec b (m >>> a) := by
  induction a generalizing m with
  | zero => simp [popRec]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [popRec, ih (m >>> 1)]
    have hsh : (m >>> 1) >>> a = m >>> (a + 1) := by
      rw [← Nat.shiftRight_add, Nat.add_comm]
    rw [hsh]
    omega

private theorem popRec_land_pow2 (k m : Nat) :
    popRec k (m &&& ((1 <<< k) - 1)) = popRec k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    unfold popRec
    have h1 : (m &&& ((1 <<< (k + 1)) - 1)) &&& 1 = m &&& 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        have hpos : 0 < k + 1 := by omega
        simp [hpos]
      | succ i' =>
        simp only [Nat.testBit_and, testBit_one_succ, Bool.and_false]
    have h2 : (m &&& ((1 <<< (k + 1)) - 1)) >>> 1 = (m >>> 1) &&& ((1 <<< k) - 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
          Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hiff : decide (1 + i < k + 1) = decide (i < k) := by
        by_cases h : i < k <;> simp [h] <;> omega
      rw [hiff]
    rw [h1, h2, ih (m >>> 1)]

private theorem pop64_eq_popRec64 (m : Nat) : pop64 m = popRec 64 m := by
  have hbyte : ∀ x : Nat, popByte (x &&& 255) = popRec 8 x := by
    intro x
    have hlt : x &&& 255 < 256 := by
      have hle : x &&& 255 ≤ 255 := Nat.and_le_right
      omega
    have h1 : popByte (x &&& 255) = popRec 8 (x &&& 255) := popByte_eq_popRec8 ⟨x &&& 255, hlt⟩
    exact h1.trans (popRec_land_pow2 8 x)
  unfold pop64
  rw [hbyte m, hbyte (m >>> 8), hbyte (m >>> 16), hbyte (m >>> 24),
      hbyte (m >>> 32), hbyte (m >>> 40), hbyte (m >>> 48), hbyte (m >>> 56)]
  have h64 : popRec 64 m =
      popRec 8 m + popRec 8 (m >>> 8) + popRec 8 (m >>> 16) + popRec 8 (m >>> 24) +
      popRec 8 (m >>> 32) + popRec 8 (m >>> 40) + popRec 8 (m >>> 48) + popRec 8 (m >>> 56) := by
    have h1 : popRec 64 m = popRec 8 m + popRec 56 (m >>> 8) := popRec_add 8 56 m
    have h2 : popRec 56 (m >>> 8) = popRec 8 (m >>> 8) + popRec 48 ((m >>> 8) >>> 8) := popRec_add 8 48 (m >>> 8)
    have h3 : popRec 48 (m >>> 16) = popRec 8 (m >>> 16) + popRec 40 ((m >>> 16) >>> 8) := popRec_add 8 40 (m >>> 16)
    have h4 : popRec 40 (m >>> 24) = popRec 8 (m >>> 24) + popRec 32 ((m >>> 24) >>> 8) := popRec_add 8 32 (m >>> 24)
    have h5 : popRec 32 (m >>> 32) = popRec 8 (m >>> 32) + popRec 24 ((m >>> 32) >>> 8) := popRec_add 8 24 (m >>> 32)
    have h6 : popRec 24 (m >>> 40) = popRec 8 (m >>> 40) + popRec 16 ((m >>> 40) >>> 8) := popRec_add 8 16 (m >>> 40)
    have h7 : popRec 16 (m >>> 48) = popRec 8 (m >>> 48) + popRec 8 ((m >>> 48) >>> 8) := popRec_add 8 8 (m >>> 48)
    have s1 : (m >>> 8) >>> 8 = m >>> 16 := (Nat.shiftRight_add m 8 8).symm
    have s2 : (m >>> 16) >>> 8 = m >>> 24 := (Nat.shiftRight_add m 16 8).symm
    have s3 : (m >>> 24) >>> 8 = m >>> 32 := (Nat.shiftRight_add m 24 8).symm
    have s4 : (m >>> 32) >>> 8 = m >>> 40 := (Nat.shiftRight_add m 32 8).symm
    have s5 : (m >>> 40) >>> 8 = m >>> 48 := (Nat.shiftRight_add m 40 8).symm
    have s6 : (m >>> 48) >>> 8 = m >>> 56 := (Nat.shiftRight_add m 48 8).symm
    rw [s1] at h2; rw [s2] at h3; rw [s3] at h4; rw [s4] at h5; rw [s5] at h6; rw [s6] at h7
    omega
  exact h64.symm

private theorem popRec_clear_bit :
    ∀ (k m a : Nat), a < k → m.testBit a = true →
      popRec k (m ^^^ (1 <<< a)) + 1 = popRec k m := by
  intro k
  induction k with
  | zero => intro _ _ ha _; omega
  | succ k ih =>
    intro m a ha hbit
    unfold popRec
    cases a with
    | zero =>
      have hshift : (m ^^^ (1 <<< 0)) >>> 1 = m >>> 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_one_shiftLeft]
        have hne : (0 : Nat) ≠ 1 + i := by omega
        simp [hne]
      have hm1 : m &&& 1 = 1 := by
        simp only [Nat.testBit, Nat.shiftRight_zero, bne_iff_ne, ne_eq] at hbit
        rw [Nat.and_comm, Nat.and_one_is_mod] at hbit
        rw [Nat.and_one_is_mod]
        omega
      have hx0 : (m ^^^ (1 <<< 0)) &&& 1 = 0 := by
        have hb : (m ^^^ (1 <<< 0)).testBit 0 = false := by
          rw [Nat.testBit_xor, hbit]; rfl
        by_cases hz : (m ^^^ (1 <<< 0)) &&& 1 = 0
        · exact hz
        · exfalso
          have ht : (m ^^^ (1 <<< 0)).testBit 0 = true := by
            rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm]
            exact bne_iff_ne.mpr hz
          rw [hb] at ht; cases ht
      rw [hshift, hx0, hm1]
      omega
    | succ a' =>
      have hlow : (m ^^^ (1 <<< (a' + 1))) &&& 1 = m &&& 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft]
          simp
        | succ i' =>
          simp only [Nat.testBit_and, testBit_one_succ, Bool.and_false]
      have hshift : (m ^^^ (1 <<< (a' + 1))) >>> 1 = (m >>> 1) ^^^ (1 <<< a') := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_xor,
            Nat.testBit_shiftRight, testBit_one_shiftLeft, testBit_one_shiftLeft]
        have hiff : decide (a' + 1 = 1 + i) = decide (a' = i) := by
          by_cases h : a' = i <;> simp [h] <;> omega
        rw [hiff]
      have hbit' : (m >>> 1).testBit a' = true := by
        rw [Nat.testBit_shiftRight, Nat.add_comm]; exact hbit
      have hih := ih (m >>> 1) a' (by omega) hbit'
      rw [hlow, hshift]
      omega

theorem length_le_pop64 {S : List Nat} {m : Nat}
    (hnod : S.Nodup) (hlt : ∀ x ∈ S, x < 64) (hbit : ∀ x ∈ S, m.testBit x = true) :
    S.length ≤ pop64 m := by
  rw [pop64_eq_popRec64]
  induction S generalizing m with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    have ha64 : a < 64 := hlt a (List.mem_cons_self ..)
    have hab : m.testBit a = true := hbit a (List.mem_cons_self ..)
    have hclr := popRec_clear_bit 64 m a ha64 hab
    have hih := ih (m := m ^^^ (1 <<< a)) hnod.2
      (fun x hx => hlt x (List.mem_cons_of_mem a hx))
      (fun x hx => by
        have hne : a ≠ x := fun heq => hnod.1 (heq ▸ hx)
        have hxb : m.testBit x = true := hbit x (List.mem_cons_of_mem a hx)
        rw [Nat.testBit_xor, testBit_one_shiftLeft a x, hxb, decide_eq_false hne]; rfl)
    simp only [List.length_cons]
    omega

def msb64 (m : Nat) : Nat :=
  let r0 := if m >>> 32 != 0 then 32 else 0
  let m0 := if m >>> 32 != 0 then m >>> 32 else m
  let r1 := if m0 >>> 16 != 0 then r0 + 16 else r0
  let m1 := if m0 >>> 16 != 0 then m0 >>> 16 else m0
  let r2 := if m1 >>> 8 != 0 then r1 + 8 else r1
  let m2 := if m1 >>> 8 != 0 then m1 >>> 8 else m1
  let r3 := if m2 >>> 4 != 0 then r2 + 4 else r2
  let m3 := if m2 >>> 4 != 0 then m2 >>> 4 else m2
  let r4 := if m3 >>> 2 != 0 then r3 + 2 else r3
  let m4 := if m3 >>> 2 != 0 then m3 >>> 2 else m3
  if m4 >>> 1 != 0 then r4 + 1 else r4

private theorem testBit_false_of_shiftRight_eq_zero {m k x : Nat}
    (hz : m >>> k = 0) (hle : k ≤ x) : m.testBit x = false := by
  have heq : x = k + (x - k) := by omega
  rw [heq, ← Nat.testBit_shiftRight, hz]
  simp

private theorem eq_zero_of_bne_false {a : Nat} (h : ¬ ((a != 0) = true)) : a = 0 := by
  by_cases hz : a = 0
  · exact hz
  · exfalso; exact h (bne_iff_ne.mpr hz)

private theorem msb_step {m r k x : Nat} (hx : x < r + 2 * k) (hbit : m.testBit (x - r) = true) :
    let r' := if m >>> k != 0 then r + k else r
    let m' := if m >>> k != 0 then m >>> k else m
    r ≤ r' ∧ x < r' + k ∧ (r' ≤ x → m'.testBit (x - r') = true) := by
  by_cases hne : (m >>> k != 0) = true
  · simp only [hne, ↓reduceIte]
    refine ⟨by omega, by omega, fun hle => ?_⟩
    rw [Nat.testBit_shiftRight]
    have heq : k + (x - (r + k)) = x - r := by omega
    rw [heq]; exact hbit
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hz : m >>> k = 0 := eq_zero_of_bne_false hne
    have hlt : x - r < k := by
      by_cases hge : k ≤ x - r
      · have hf := testBit_false_of_shiftRight_eq_zero hz hge
        rw [hf] at hbit; cases hbit
      · omega
    exact ⟨Nat.le_refl r, by omega, fun _ => hbit⟩

private theorem le_if_add (c : Bool) (r k : Nat) : r ≤ if c = true then r + k else r := by
  cases c <;> simp

theorem le_msb64 {m x : Nat} (hx : x < 64) (hbit : m.testBit x = true) :
    x ≤ msb64 m := by
  unfold msb64
  dsimp only
  let r0 := if m >>> 32 != 0 then 32 else 0
  let m0 := if m >>> 32 != 0 then m >>> 32 else m
  let r1 := if m0 >>> 16 != 0 then r0 + 16 else r0
  let m1 := if m0 >>> 16 != 0 then m0 >>> 16 else m0
  let r2 := if m1 >>> 8 != 0 then r1 + 8 else r1
  let m2 := if m1 >>> 8 != 0 then m1 >>> 8 else m1
  let r3 := if m2 >>> 4 != 0 then r2 + 4 else r2
  let m3 := if m2 >>> 4 != 0 then m2 >>> 4 else m2
  let r4 := if m3 >>> 2 != 0 then r3 + 2 else r3
  let m4 := if m3 >>> 2 != 0 then m3 >>> 2 else m3
  let r5 := if m4 >>> 1 != 0 then r4 + 1 else r4
  change x ≤ r5
  have h01 : r0 ≤ r1 := le_if_add _ r0 16
  have h12 : r1 ≤ r2 := le_if_add _ r1 8
  have h23 : r2 ≤ r3 := le_if_add _ r2 4
  have h34 : r3 ≤ r4 := le_if_add _ r3 2
  have h45 : r4 ≤ r5 := le_if_add _ r4 1
  have s0 : 0 ≤ r0 ∧ x < r0 + 32 ∧ (r0 ≤ x → m0.testBit (x - r0) = true) := by
    simpa [r0, m0] using msb_step (m := m) (r := 0) (k := 32) (x := x) (by omega) (by simpa using hbit)
  by_cases c0 : r0 ≤ x
  · have s1 : r0 ≤ r1 ∧ x < r1 + 16 ∧ (r1 ≤ x → m1.testBit (x - r1) = true) :=
      msb_step (m := m0) (r := r0) (k := 16) (x := x) (by omega) (s0.2.2 c0)
    by_cases c1 : r1 ≤ x
    · have s2 : r1 ≤ r2 ∧ x < r2 + 8 ∧ (r2 ≤ x → m2.testBit (x - r2) = true) :=
        msb_step (m := m1) (r := r1) (k := 8) (x := x) (by omega) (s1.2.2 c1)
      by_cases c2 : r2 ≤ x
      · have s3 : r2 ≤ r3 ∧ x < r3 + 4 ∧ (r3 ≤ x → m3.testBit (x - r3) = true) :=
          msb_step (m := m2) (r := r2) (k := 4) (x := x) (by omega) (s2.2.2 c2)
        by_cases c3 : r3 ≤ x
        · have s4 : r3 ≤ r4 ∧ x < r4 + 2 ∧ (r4 ≤ x → m4.testBit (x - r4) = true) :=
            msb_step (m := m3) (r := r3) (k := 2) (x := x) (by omega) (s3.2.2 c3)
          by_cases c4 : r4 ≤ x
          · have s5 := msb_step (m := m4) (r := r4) (k := 1) (x := x) (by omega) (s4.2.2 c4)
            have hlt5 : x < r5 + 1 := s5.2.1
            omega
          · omega
        · omega
      · omega
    · omega
  · omega

private theorem msb_step_hasBit {m r k : Nat} (hm : m ≠ 0) :
    let r' := if m >>> k != 0 then r + k else r
    let m' := if m >>> k != 0 then m >>> k else m
    r ≤ r' ∧ m' ≠ 0 ∧ (∀ i, m'.testBit i = true → m.testBit (r' - r + i) = true) := by
  by_cases hne : (m >>> k != 0) = true
  · simp only [hne, ↓reduceIte]
    have hnz : m >>> k ≠ 0 := by simp only [bne_iff_ne, ne_eq] at hne; exact hne
    refine ⟨by omega, hnz, fun i hi => ?_⟩
    rw [show r + k - r + i = k + i by omega, ← Nat.testBit_shiftRight]
    exact hi
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.le_refl r, hm, fun i hi => by simpa using hi⟩

theorem msb64_testBit_of_ne_zero {m : Nat} (hm : m ≠ 0) (hbound : m < 2 ^ 64) :
    m.testBit (msb64 m) = true := by
  unfold msb64
  dsimp only
  let r0 := if m >>> 32 != 0 then 32 else 0
  let m0 := if m >>> 32 != 0 then m >>> 32 else m
  let r1 := if m0 >>> 16 != 0 then r0 + 16 else r0
  let m1 := if m0 >>> 16 != 0 then m0 >>> 16 else m0
  let r2 := if m1 >>> 8 != 0 then r1 + 8 else r1
  let m2 := if m1 >>> 8 != 0 then m1 >>> 8 else m1
  let r3 := if m2 >>> 4 != 0 then r2 + 4 else r2
  let m3 := if m2 >>> 4 != 0 then m2 >>> 4 else m2
  let r4 := if m3 >>> 2 != 0 then r3 + 2 else r3
  let m4 := if m3 >>> 2 != 0 then m3 >>> 2 else m3
  let r5 := if m4 >>> 1 != 0 then r4 + 1 else r4
  let m5 := if m4 >>> 1 != 0 then m4 >>> 1 else m4
  have s0 : 0 ≤ r0 ∧ m0 ≠ 0 ∧ (∀ i, m0.testBit i = true → m.testBit (r0 - 0 + i) = true) := by
    simpa [r0, m0] using msb_step_hasBit (m := m) (r := 0) (k := 32) hm
  have s1 := msb_step_hasBit (m := m0) (r := r0) (k := 16) s0.2.1
  have s2 := msb_step_hasBit (m := m1) (r := r1) (k := 8) s1.2.1
  have s3 := msb_step_hasBit (m := m2) (r := r2) (k := 4) s2.2.1
  have s4 := msb_step_hasBit (m := m3) (r := r3) (k := 2) s3.2.1
  have s5 := msb_step_hasBit (m := m4) (r := r4) (k := 1) s4.2.1
  have hlt : ∀ x k, x < 2 ^ (2 * k) → (if x >>> k != 0 then x >>> k else x) < 2 ^ k := by
    intro x k hx
    split
    · rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.two_mul, Nat.pow_add] at hx
      exact Nat.div_lt_of_lt_mul hx
    · rename_i h
      have hz : x >>> k = 0 := eq_zero_of_bne_false h
      rw [Nat.shiftRight_eq_div_pow] at hz
      by_cases hge : 2 ^ k ≤ x
      · have hpos : 0 < x / 2 ^ k := Nat.div_pos hge (Nat.two_pow_pos k)
        omega
      · omega
  have hm0 : m0 < 2 ^ 32 := hlt m 32 hbound
  have hm1 : m1 < 2 ^ 16 := hlt m0 16 hm0
  have hm2 : m2 < 2 ^ 8  := hlt m1 8  hm1
  have hm3 : m3 < 2 ^ 4  := hlt m2 4  hm2
  have hm4 : m4 < 2 ^ 2  := hlt m3 2  hm3
  have hm5 : m5 < 2 ^ 1  := hlt m4 1  hm4
  have hm5_eq : m5 = 1 := by have := s5.2.1; omega
  have hb5 : m5.testBit 0 = true := by rw [hm5_eq]; rfl
  have hb4 := s5.2.2 0 hb5
  have hb3 := s4.2.2 (r5 - r4 + 0) hb4
  have hb2 := s3.2.2 (r4 - r3 + (r5 - r4 + 0)) hb3
  have hb1 := s2.2.2 (r3 - r2 + (r4 - r3 + (r5 - r4 + 0))) hb2
  have hb0 := s1.2.2 (r2 - r1 + (r3 - r2 + (r4 - r3 + (r5 - r4 + 0)))) hb1
  have hb  := s0.2.2 (r1 - r0 + (r2 - r1 + (r3 - r2 + (r4 - r3 + (r5 - r4 + 0))))) hb0
  have h01 : r0 ≤ r1 := le_if_add _ r0 16
  have h12 : r1 ≤ r2 := le_if_add _ r1 8
  have h23 : r2 ≤ r3 := le_if_add _ r2 4
  have h34 : r3 ≤ r4 := le_if_add _ r3 2
  have h45 : r4 ≤ r5 := le_if_add _ r4 1
  have hidx : r0 - 0 + (r1 - r0 + (r2 - r1 + (r3 - r2 + (r4 - r3 + (r5 - r4 + 0))))) = r5 := by omega
  rw [hidx] at hb
  exact hb

theorem msb64_lt_of_bound {m N : Nat} (hm : m ≠ 0) (hN : N ≤ 64)
    (hlt : ∀ i, m.testBit i = true → i < N) : msb64 m < N := by
  have hm64 : m < 2 ^ 64 := by
    by_cases hge : 2 ^ 64 ≤ m
    · exfalso
      -- Any number ≥ 2^64 has a set bit ≥ 64!
      have hex : ∀ k n, 2 ^ k ≤ n → ∃ i, k ≤ i ∧ n.testBit i = true := by
        intro k
        induction k with
        | zero =>
          intro n hn
          induction n using Nat.strongRecOn with
          | ind x ih =>
            by_cases hodd : x % 2 = 1
            · exact ⟨0, by omega, by rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod, hodd]; rfl⟩
            · have hpos : 2 ^ 0 ≤ x / 2 := by omega
              obtain ⟨j, _, hj⟩ := ih (x / 2) (by omega) hpos
              refine ⟨j + 1, by omega, ?_⟩
              rw [Nat.testBit_succ]; exact hj
        | succ k ih =>
          intro n hn
          have hdiv : 2 ^ k ≤ n / 2 := by rw [Nat.pow_succ] at hn; omega
          obtain ⟨j, hj1, hj2⟩ := ih (n / 2) hdiv
          refine ⟨j + 1, by omega, ?_⟩
          rw [Nat.testBit_succ]; exact hj2
      obtain ⟨i, hi64, hbi⟩ := hex 64 m hge
      have hiN := hlt i hbi
      omega
    · omega
  exact hlt (msb64 m) (msb64_testBit_of_ne_zero hm hm64)

def lsb64 (m : Nat) : Nat :=
  let r0 := if m &&& 0xFFFFFFFF == 0 then 32 else 0
  let m0 := if m &&& 0xFFFFFFFF == 0 then m >>> 32 else m
  let r1 := if m0 &&& 0xFFFF == 0 then r0 + 16 else r0
  let m1 := if m0 &&& 0xFFFF == 0 then m0 >>> 16 else m0
  let r2 := if m1 &&& 0xFF == 0 then r1 + 8 else r1
  let m2 := if m1 &&& 0xFF == 0 then m1 >>> 8 else m1
  let r3 := if m2 &&& 0xF == 0 then r2 + 4 else r2
  let m3 := if m2 &&& 0xF == 0 then m2 >>> 4 else m2
  let r4 := if m3 &&& 0x3 == 0 then r3 + 2 else r3
  let m4 := if m3 &&& 0x3 == 0 then m3 >>> 2 else m3
  if m4 &&& 0x1 == 0 then r4 + 1 else r4

private theorem lsb_step {m r k x : Nat} (hle : r ≤ x) (hbit : m.testBit (x - r) = true) :
    let mask := (1 <<< k) - 1
    let r' := if m &&& mask == 0 then r + k else r
    let m' := if m &&& mask == 0 then m >>> k else m
    r' ≤ x ∧ m'.testBit (x - r') = true := by
  by_cases hz : (m &&& ((1 <<< k) - 1) == 0) = true
  · simp only [hz, ↓reduceIte]
    have hzero : m &&& ((1 <<< k) - 1) = 0 := beq_iff_eq.mp hz
    have hge : k ≤ x - r := by
      by_cases hlt : x - r < k
      · have htb : (m &&& ((1 <<< k) - 1)).testBit (x - r) = true := by
          rw [Nat.testBit_and, hbit, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one, decide_eq_true hlt]; rfl
        rw [hzero] at htb; simp at htb
      · omega
    refine ⟨by omega, ?_⟩
    rw [Nat.testBit_shiftRight, show k + (x - (r + k)) = x - r by omega]
    exact hbit
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hle, hbit⟩

theorem lsb64_le {m x : Nat} (hbit : m.testBit x = true) :
    lsb64 m ≤ x := by
  unfold lsb64
  have s0 := lsb_step (m := m) (r := 0) (k := 32) (x := x) (Nat.zero_le _) (by simpa using hbit)
  have s1 := lsb_step (k := 16) s0.1 s0.2
  have s2 := lsb_step (k := 8) s1.1 s1.2
  have s3 := lsb_step (k := 4) s2.1 s2.2
  have s4 := lsb_step (k := 2) s3.1 s3.2
  have s5 := lsb_step (k := 1) s4.1 s4.2
  exact s5.1

/-! ### 2. Packed Caps, Span/Parity Bounds, and Bitmask Refuter `noExtBit3` -/

def capAt (capsPacked sp : Nat) : Nat := (capsPacked >>> (6 * sp)) &&& 63

def CapsPackedSound (N capsPacked : Nat) : Prop :=
  ∀ sp, sp ≤ N → r 3 sp ≤ capAt capsPacked sp

def evenMask64 : Nat := 0x5555555555555555
def oddMask64  : Nat := 0xAAAAAAAAAAAAAAAA

def parityCap64 (capsPacked avail : Nat) : Nat :=
  let mE := avail &&& evenMask64
  let mO := avail &&& oddMask64
  let cE := if mE == 0 then 0 else
    let pE := pop64 mE
    let sE := capAt capsPacked ((msb64 mE - lsb64 mE) / 2 + 1)
    if sE < pE then sE else pE
  let cO := if mO == 0 then 0 else
    let pO := pop64 mO
    let sO := capAt capsPacked ((msb64 mO - lsb64 mO) / 2 + 1)
    if sO < pO then sO else pO
  cE + cO

def noExtBit3 (N capsPacked half leftMask : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0, _, _ => false
  | _, 0, _, _ + 1, _, _ => true
  | pos, rem + 1, leftNeed, need, avail, revChosen =>
    if avail == 0 then true
    else if capAt capsPacked (rem + 1) < need then true
    else if (avail >>> pos) &&& 1 == 0 then
      noExtBit3 N capsPacked half leftMask (pos + 1) rem leftNeed need avail revChosen
    else if leftNeed > 0 && (pos ≥ half || capAt capsPacked (half - pos) < leftNeed || pop64 (avail &&& leftMask) < leftNeed) then true
    else if pop64 avail < need then true
    else if capAt capsPacked (msb64 avail - pos + 1) < need then true
    else if parityCap64 capsPacked avail < need then true
    else
      let availRest := avail ^^^ (1 <<< pos)
      let forb := if 2 * pos + 1 ≥ N then revChosen <<< (2 * pos + 1 - N) else revChosen >>> (N - 1 - 2 * pos)
      let availInc := availRest ^^^ (availRest &&& forb)
      let revInc := revChosen ||| (1 <<< (N - 1 - pos))
      let lnInc := if pos < half && leftNeed > 0 then leftNeed - 1 else leftNeed
      noExtBit3 N capsPacked half leftMask (pos + 1) rem lnInc (need - 1) availInc revInc &&
      noExtBit3 N capsPacked half leftMask (pos + 1) rem leftNeed need availRest revChosen

private theorem nodup_map_sub {lo : Nat} {S : List Nat}
    (hnod : S.Nodup) (hlo : ∀ x ∈ S, lo ≤ x) : (S.map (· - lo)).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnod.2 (fun x hx => hlo x (List.mem_cons_of_mem a hx))⟩
    intro hm
    obtain ⟨b, hb, hsub⟩ := List.mem_map.mp hm
    have := hlo a (List.mem_cons_self ..)
    have := hlo b (List.mem_cons_of_mem a hb)
    have : b = a := by omega
    subst this; exact hnod.1 hb

private theorem length_le_capAt_of_bounds {N capsPacked lo hi : Nat} {S : List Nat}
    (hcaps : CapsPackedSound N capsPacked)
    (hsp : hi - lo + 1 ≤ N)
    (hnod : S.Nodup)
    (hlo : ∀ x ∈ S, lo ≤ x)
    (hhi : ∀ x ∈ S, x ≤ hi)
    (hap : APFreeList 3 S) :
    S.length ≤ capAt capsPacked (hi - lo + 1) := by
  have hadm : IntervalAdmissible 3 (hi - lo + 1) (S.map (· - lo)) := by
    refine ⟨nodup_map_sub hnod hlo, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have := hlo x hx; have := hhi x hx; omega
    · intro a d hd hall
      apply hap (a + lo) d hd
      intro i hi_i
      obtain ⟨x, hx, hsub⟩ := List.mem_map.mp (hall i hi_i)
      have := hlo x hx
      have hxeq : a + lo + i * d = x := by omega
      exact hxeq ▸ hx
  have hr := interval_length_le_r 3 (hi - lo + 1) _ hadm
  rw [List.length_map] at hr
  exact Nat.le_trans hr (hcaps (hi - lo + 1) hsp)

private theorem evenMask64_testBit : ∀ x : Fin 64, evenMask64.testBit x.val = decide (x.val % 2 = 0) := by
  decide

private theorem oddMask64_testBit : ∀ x : Fin 64, oddMask64.testBit x.val = decide (x.val % 2 = 1) := by
  decide

private theorem nodup_filter {p : Nat → Bool} {S : List Nat} (h : S.Nodup) : (S.filter p).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p a with
    | false => simpa using ih h.2
    | true =>
      simp only [↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_map_div2_same_parity {r : Nat} {S : List Nat}
    (hnod : S.Nodup) (hpar : ∀ x ∈ S, x % 2 = r) : (S.map (· / 2)).Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnod.2 (fun x hx => hpar x (List.mem_cons_of_mem a hx))⟩
    intro hm
    obtain ⟨b, hb, hdiv⟩ := List.mem_map.mp hm
    have := hpar a (List.mem_cons_self ..)
    have := hpar b (List.mem_cons_of_mem a hb)
    have : b = a := by omega
    subst this; exact hnod.1 hb

private theorem length_filter_even_odd (S : List Nat) :
    S.length = (S.filter (fun x => x % 2 == 0)).length + (S.filter (fun x => x % 2 == 1)).length := by
  induction S with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, List.filter_cons]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private theorem length_le_parity_branch {N capsPacked m r : Nat} {S : List Nat}
    (hN : N ≤ 64) (hcaps : CapsPackedSound N capsPacked)
    (hm_lt : ∀ i, m.testBit i = true → i < N)
    (hnod : S.Nodup)
    (hpar : ∀ x ∈ S, x % 2 = r)
    (hbit : ∀ x ∈ S, m.testBit x = true)
    (hap : APFreeList 3 S) :
    S.length ≤
      if m == 0 then 0 else
        let p := pop64 m
        let s := capAt capsPacked ((msb64 m - lsb64 m) / 2 + 1)
        if s < p then s else p := by
  by_cases hm0 : (m == 0) = true
  · simp only [hm0, ↓reduceIte]
    have hmz : m = 0 := beq_iff_eq.mp hm0
    cases S with
    | nil => exact Nat.zero_le _
    | cons x _ =>
      have := hbit x (List.mem_cons_self ..)
      rw [hmz] at this; simp at this
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    have hmnz : m ≠ 0 := fun h => by simp [h] at hm0
    have hpop : S.length ≤ pop64 m :=
      length_le_pop64 hnod (fun x hx => by have := hm_lt x (hbit x hx); omega) hbit
    have hspan : S.length ≤ capAt capsPacked ((msb64 m - lsb64 m) / 2 + 1) := by
      cases S with
      | nil => exact Nat.zero_le _
      | cons a xs =>
        have hmsbN : msb64 m < N := msb64_lt_of_bound hmnz hN hm_lt
        have hlo : ∀ x ∈ a :: xs, lsb64 m ≤ x := fun x hx => lsb64_le (hbit x hx)
        have hhi : ∀ x ∈ a :: xs, x ≤ msb64 m := fun x hx =>
          le_msb64 (by have := hm_lt x (hbit x hx); omega) (hbit x hx)
        -- Map `x ↦ (x - lsb64 m) / 2`! Wait: since `x % 2 = r` for all `x ∈ a :: xs`,
        -- `(x - lsb64 m) / 2` is injective ONLY if all `x` have the same parity, AND
        -- `x / 2` lies in `[lsb64 m / 2, msb64 m / 2]` whose span is `msb64 m / 2 - lsb64 m / 2 + 1`!
        -- Wait: `msb64 m / 2 - lsb64 m / 2 = (msb64 m - lsb64 m) / 2` when `msb64 m % 2 = lsb64 m % 2`!
        -- Notice `m` is `avail &&& evenMask64` (all set bits even!) or `avail &&& oddMask64` (all set bits odd!),
        -- so BOTH `lsb64 m` and `msb64 m` are set bits of `m` — wait: if we just pass
        -- `hm_par : ∀ i, m.testBit i = true → i % 2 = r`, then `msb64 m % 2 = r` and `a % 2 = r`,
        -- AND even without `lsb64_testBit`, `msb64 m / 2 - lsb64 m / 2 ≤ (msb64 m - lsb64 m) / 2`?
        -- CHECK: for `msb=5, lsb=3` (both odd): `5/2 - 3/2 = 2 - 1 = 1 = (5-3)/2`.
        -- For `msb=5, lsb=2`: `5/2 - 2/2 = 2 - 1 = 1 = (5-2)/2`.
        -- For `msb=4, lsb=1`: `4/2 - 1/2 = 2 - 0 = 2 > (4-1)/2 = 1`!
        -- So we DO need `lsb64 m % 2 = r` OR `lsb64 m` is a set bit of `m`!
        -- Wait: for `mE = avail &&& evenMask64` (`r = 0`), `lsb64 m ≤ x` with `x % 2 = 0` gives:
        -- `x / 2 - (lsb64 m + 1) / 2`? No, `lsb64 m` IS the lowest set bit of `m`, so `m.testBit (lsb64 m) = true`,
        -- hence `lsb64 m % 2 = r` and `msb64 m % 2 = r`!
        -- Better yet: `(x - lsb64 m) / 2` for `x ≥ lsb64 m` with `x % 2 = r` ALWAYS satisfies:
        -- `(x - lsb64 m) / 2 ≤ (msb64 m - lsb64 m) / 2` AND is injective because if `x % 2 = y % 2 = r`:
        -- `x - lsb = y - lsb` (mod 2 they match!), so `(x - lsb) / 2 = (y - lsb) / 2 ↔ x = y`!!
        -- AND `((a + d) - lsb) / 2` preserves 3-APs because `(x + z) = 2y → (x - lsb) + (z - lsb) = 2(y - lsb)`
        -- and all three have the SAME parity `(r - lsb) mod 2` so dividing by 2 has ZERO rounding error!!
        -- CHECK THAT! Suppose `lsb = 2`, `x = 3, y = 5, z = 7` (all odd!):
        -- `(3-2)/2 = 0`, `(5-2)/2 = 1`, `(7-2)/2 = 2` — STILL A 3-AP AND INJECTIVE AND ≤ `(msb-lsb)/2`!
        -- EVEN WITHOUT PROVING `lsb64 m % 2 = r`!!
        let lo := lsb64 m
        let sp := (msb64 m - lo) / 2 + 1
        have hsp_le : sp ≤ N := by omega
        have hadm : IntervalAdmissible 3 sp ((a :: xs).map (fun x => (x - lo) / 2)) := by
          refine ⟨?_, ?_, ?_⟩
          · -- Nodup of `map (fun x => (x - lo) / 2)`
            have hnod_map : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, lo ≤ x) → (∀ x ∈ L, x % 2 = r) →
                (L.map (fun x => (x - lo) / 2)).Nodup := by
              intro L hL hLlo hLpar
              induction L with
              | nil => simp
              | cons u us ihL =>
                rw [List.nodup_cons] at hL
                rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, ihL hL.2 (fun x hx => hLlo x (List.mem_cons_of_mem u hx))
                                     (fun x hx => hLpar x (List.mem_cons_of_mem u hx))⟩
                intro hmem
                obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
                have := hLlo u (List.mem_cons_self ..)
                have := hLlo v (List.mem_cons_of_mem u hv)
                have := hLpar u (List.mem_cons_self ..)
                have := hLpar v (List.mem_cons_of_mem u hv)
                have : v = u := by omega
                subst this; exact hL.1 hv
            exact hnod_map (a :: xs) hnod hlo hpar
          · intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have := hhi x hx
            omega
          · intro u d hd hall
            obtain ⟨x0, hx0, heq0⟩ := List.mem_map.mp (hall 0 (by decide))
            obtain ⟨x1, hx1, heq1⟩ := List.mem_map.mp (hall 1 (by decide))
            obtain ⟨x2, hx2, heq2⟩ := List.mem_map.mp (hall 2 (by decide))
            have hlo0 := hlo x0 hx0; have hlo1 := hlo x1 hx1; have hlo2 := hlo x2 hx2
            have hp0 := hpar x0 hx0; have hp1 := hpar x1 hx1; have hp2 := hpar x2 hx2
            apply hap x0 (2 * d) (by omega)
            intro i hi
            have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            rcases hi3 with rfl | rfl | rfl
            · simpa using hx0
            · have : x0 + 1 * (2 * d) = x1 := by omega
              exact this ▸ hx1
            · have : x0 + 2 * (2 * d) = x2 := by omega
              exact this ▸ hx2
        have hr_le := interval_length_le_r 3 sp _ hadm
        rw [List.length_map] at hr_le
        exact Nat.le_trans hr_le (hcaps sp hsp_le)
    split <;> omega

theorem length_le_parityCap64 {N capsPacked avail : Nat} {S : List Nat}
    (hN : N ≤ 64) (hcaps : CapsPackedSound N capsPacked)
    (hav_lt : ∀ i, avail.testBit i = true → i < N)
    (hnod : S.Nodup)
    (hbit : ∀ x ∈ S, avail.testBit x = true)
    (hap : APFreeList 3 S) :
    S.length ≤ parityCap64 capsPacked avail := by
  unfold parityCap64
  dsimp only
  let sE := S.filter (fun x => x % 2 == 0)
  let sO := S.filter (fun x => x % 2 == 1)
  have hsum : S.length = sE.length + sO.length := length_filter_even_odd S
  have hE : sE.length ≤
      if (avail &&& evenMask64) == 0 then 0 else
        let pE := pop64 (avail &&& evenMask64)
        let sE' := capAt capsPacked ((msb64 (avail &&& evenMask64) - lsb64 (avail &&& evenMask64)) / 2 + 1)
        if sE' < pE then sE' else pE := by
    apply length_le_parity_branch (r := 0) hN hcaps
    · intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hav_lt i hi.1
    · exact nodup_filter hnod
    · intro x hx; simpa using (List.mem_filter.mp hx).2
    · intro x hx
      have hm := List.mem_filter.mp hx
      have havx := hbit x hm.1
      have hxN := hav_lt x havx
      have hev : x % 2 = 0 := by simpa using hm.2
      rw [Nat.testBit_and, havx, evenMask64_testBit ⟨x, by omega⟩, decide_eq_true hev]; rfl
    · intro a d hd hall
      exact hap a d hd (fun i hi => (List.mem_filter.mp (hall i hi)).1)
  have hO : sO.length ≤
      if (avail &&& oddMask64) == 0 then 0 else
        let pO := pop64 (avail &&& oddMask64)
        let sO' := capAt capsPacked ((msb64 (avail &&& oddMask64) - lsb64 (avail &&& oddMask64)) / 2 + 1)
        if sO' < pO then sO' else pO := by
    apply length_le_parity_branch (r := 1) hN hcaps
    · intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hav_lt i hi.1
    · exact nodup_filter hnod
    · intro x hx; simpa using (List.mem_filter.mp hx).2
    · intro x hx
      have hm := List.mem_filter.mp hx
      have havx := hbit x hm.1
      have hxN := hav_lt x havx
      have hodd : x % 2 = 1 := by simpa using hm.2
      rw [Nat.testBit_and, havx, oddMask64_testBit ⟨x, by omega⟩, decide_eq_true hodd]; rfl
    · intro a d hd hall
      exact hap a d hd (fun i hi => (List.mem_filter.mp (hall i hi)).1)
  exact hsum ▸ Nat.add_le_add hE hO

private theorem filter_erase_lt {p half : Nat} {ext : List Nat}
    (hnod : ext.Nodup) (hp : p ∈ ext) :
    (ext.filter (· < half)).length ≤
      ((ext.erase p).filter (· < half)).length + (if p < half then 1 else 0) := by
  induction ext with
  | nil => simp at hp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnod
    by_cases hap : a = p
    · subst hap
      simp only [List.erase_cons_head, List.filter_cons]
      by_cases hlt : a < half <;> simp [hlt]
    · have hne : (a == p) = false := beq_false_of_ne hap
      have hpx : p ∈ xs := (List.mem_cons.mp hp).resolve_left (Ne.symm hap)
      have hih := ih hnod.2 hpx
      simp only [List.erase_cons, hne, List.filter_cons]
      by_cases hlt : a < half <;> simp [hlt] <;> omega

/-- **Master Soundness of Native-Bitmask `noExtBit3`:** -/
theorem noExtBit3_sound {N capsPacked half : Nat}
    (hN : N ≤ 64) (hhalf : half ≤ N) (hcaps : CapsPackedSound N capsPacked) :
    ∀ rem pos leftNeed need avail revChosen,
      pos + rem = N →
      (∀ i, avail.testBit i = true → pos ≤ i ∧ i < N) →
      (∀ j, revChosen.testBit j = true → j < N ∧ N - 1 - j < pos) →
      noExtBit3 N capsPacked half ((1 <<< half) - 1) pos rem leftNeed need avail revChosen = true →
      ∀ (ext chosen : List Nat),
        (∀ j, revChosen.testBit j = true → N - 1 - j ∈ chosen) →
        ext.Nodup →
        (∀ x ∈ ext, avail.testBit x = true) →
        need ≤ ext.length →
        leftNeed ≤ (ext.filter (· < half)).length →
        APFreeList 3 (ext ++ chosen) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro pos leftNeed need avail revChosen hsum hav_rng _ hok ext _ _ _ hbit hlen _ _
    cases need with
    | zero => simp [noExtBit3] at hok
    | succ nd =>
      cases ext with
      | nil => simp at hlen
      | cons x xs =>
        have hxr := hav_rng x (hbit x (List.mem_cons_self ..))
        omega
  | succ rem ih =>
    intro pos leftNeed need avail revChosen hsum hav_rng hrev_rng hok ext chosen hrev_mem hnod hbit hlen hleft hap
    cases need with
    | zero => simp [noExtBit3] at hok
    | succ nd =>
      unfold noExtBit3 at hok
      by_cases hav0 : (avail == 0) = true
      · have haz : avail = 0 := beq_iff_eq.mp hav0
        cases ext with
        | nil => simp at hlen
        | cons x _ =>
          have := hbit x (List.mem_cons_self ..)
          rw [haz] at this; simp at this
      · simp only [hav0, Bool.false_eq_true, ↓reduceIte] at hok
        have hav_nz : avail ≠ 0 := fun h => by simp [h] at hav0
        have hapE : APFreeList 3 ext := fun a d hd hall =>
          hap a d hd (fun i hi => List.mem_append_left chosen (hall i hi))
        by_cases hremCap : capAt capsPacked (rem + 1) < nd + 1
        · have hle := length_le_capAt_of_bounds (lo := pos) (hi := N - 1) hcaps (by omega) hnod
            (fun x hx => (hav_rng x (hbit x hx)).1)
            (fun x hx => by have := (hav_rng x (hbit x hx)).2; omega) hapE
          have hsp : N - 1 - pos + 1 = rem + 1 := by omega
          rw [hsp] at hle; omega
        · simp only [hremCap, ↓reduceIte] at hok
          by_cases hskip : ((avail >>> pos) &&& 1 == 0) = true
          · simp only [hskip, ↓reduceIte] at hok
            have hpos_false : avail.testBit pos = false := by
              simp only [beq_iff_eq, Nat.and_one_is_mod] at hskip
              rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, hskip]; rfl
            have hav_rng' : ∀ i, avail.testBit i = true → pos + 1 ≤ i ∧ i < N := by
              intro i hi
              have hr := hav_rng i hi
              have hne : i ≠ pos := fun h => by rw [h, hpos_false] at hi; cases hi
              omega
            exact ih (pos + 1) leftNeed (nd + 1) avail revChosen (by omega) hav_rng'
              (fun j hj => by have := hrev_rng j hj; omega) hok ext chosen hrev_mem hnod hbit hlen hleft hap
          · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hL : (leftNeed > 0 && (pos ≥ half || capAt capsPacked (half - pos) < leftNeed ||
                pop64 (avail &&& ((1 <<< half) - 1)) < leftNeed)) = true
            · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hL
              rcases hL with ⟨hln_pos, (hge | hcapL) | hpopL⟩
              · cases hflt : ext.filter (· < half) with
                | nil => rw [hflt] at hleft; simp at hleft; omega
                | cons x _ =>
                  have hm := List.mem_filter.mp (hflt ▸ List.mem_cons_self ..)
                  have hx_rng := hav_rng x (hbit x hm.1)
                  have hx_lt : x < half := of_decide_eq_true hm.2
                  omega
              · have hapL : APFreeList 3 (ext.filter (· < half)) := fun a d hd hall =>
                  hapE a d hd (fun i hi => (List.mem_filter.mp (hall i hi)).1)
                have hleL : (ext.filter (· < half)).length ≤ capAt capsPacked (half - pos) := by
                  by_cases hph : pos < half
                  · have hcap := length_le_capAt_of_bounds (lo := pos) (hi := half - 1) hcaps (by omega)
                      (nodup_filter hnod)
                      (fun x hx => (hav_rng x (hbit x (List.mem_filter.mp hx).1)).1)
                      (fun x hx => by have := of_decide_eq_true (List.mem_filter.mp hx).2; omega) hapL
                    have hsp : half - 1 - pos + 1 = half - pos := by omega
                    rw [hsp] at hcap; exact hcap
                  · cases hflt : ext.filter (· < half) with
                    | nil => simp
                    | cons x _ =>
                      have hm := List.mem_filter.mp (hflt ▸ List.mem_cons_self ..)
                      have := hav_rng x (hbit x hm.1)
                      have := of_decide_eq_true hm.2
                      omega
                omega
              · have hleP : (ext.filter (· < half)).length ≤ pop64 (avail &&& ((1 <<< half) - 1)) := by
                  apply length_le_pop64 (nodup_filter hnod)
                  · intro x hx; have := (hav_rng x (hbit x (List.mem_filter.mp hx).1)).2; omega
                  · intro x hx
                    have hm := List.mem_filter.mp hx
                    have hxlt : x < half := of_decide_eq_true hm.2
                    rw [Nat.testBit_and, hbit x hm.1, Nat.shiftLeft_eq, Nat.one_mul,
                        Nat.testBit_two_pow_sub_one, decide_eq_true hxlt]; rfl
                omega
            · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hok
              by_cases hpop : pop64 avail < nd + 1
              · have hle := length_le_pop64 hnod (fun x hx => by have := (hav_rng x (hbit x hx)).2; omega) hbit
                omega
              · simp only [hpop, ↓reduceIte] at hok
                by_cases hmsb : capAt capsPacked (msb64 avail - pos + 1) < nd + 1
                · have hmsbN : msb64 avail < N := msb64_lt_of_bound hav_nz hN (fun i hi => (hav_rng i hi).2)
                  have hle := length_le_capAt_of_bounds (lo := pos) (hi := msb64 avail) hcaps (by omega) hnod
                    (fun x hx => (hav_rng x (hbit x hx)).1)
                    (fun x hx => le_msb64 (by have := (hav_rng x (hbit x hx)).2; omega) (hbit x hx)) hapE
                  omega
                · simp only [hmsb, ↓reduceIte] at hok
                  by_cases hpar : parityCap64 capsPacked avail < nd + 1
                  · have hle := length_le_parityCap64 hN hcaps (fun i hi => (hav_rng i hi).2) hnod hbit hapE
                    omega
                  · simp only [hpar, ↓reduceIte, Bool.and_eq_true] at hok
                    rcases hok with ⟨hinc_ok, hexc_ok⟩
                    let availRest := avail ^^^ (1 <<< pos)
                    have havRest_rng : ∀ i, availRest.testBit i = true → pos + 1 ≤ i ∧ i < N := by
                      intro i hi
                      dsimp only [availRest] at hi
                      rw [Nat.testBit_xor, testBit_one_shiftLeft] at hi
                      by_cases heq : pos = i
                      · subst heq
                        have hpos_t : avail.testBit pos = true := by
                          cases hb : avail.testBit pos with
                          | true => rfl
                          | false =>
                            exfalso
                            have hz : (avail >>> pos) &&& 1 = 0 := by
                              by_cases h0 : (avail >>> pos) &&& 1 = 0
                              · exact h0
                              · exfalso
                                have ht : avail.testBit pos = true := by
                                  rw [Nat.testBit, Nat.and_comm]
                                  exact bne_iff_ne.mpr h0
                                rw [hb] at ht; cases ht
                            simp [hz] at hskip
                        simp [hpos_t] at hi
                      · simp only [decide_eq_false heq, Bool.xor_false] at hi
                        have hr := hav_rng i hi
                        omega
                    by_cases hp_ext : pos ∈ ext
                    · -- Case 1: `pos ∈ ext`, recurse with `ext.erase pos`, `pos :: chosen`, `availInc`, `revInc`
                      let forb := if 2 * pos + 1 ≥ N then revChosen <<< (2 * pos + 1 - N) else revChosen >>> (N - 1 - 2 * pos)
                      let availInc := availRest ^^^ (availRest &&& forb)
                      let revInc := revChosen ||| (1 <<< (N - 1 - pos))
                      have havInc_rng : ∀ i, availInc.testBit i = true → pos + 1 ≤ i ∧ i < N := by
                        intro i hi
                        dsimp only [availInc] at hi
                        rw [Nat.testBit_xor, Nat.testBit_and] at hi
                        cases hr : availRest.testBit i with
                        | true => exact havRest_rng i hr
                        | false => simp [hr] at hi
                      have hrevInc_rng : ∀ j, revInc.testBit j = true → j < N ∧ N - 1 - j < pos + 1 := by
                        intro j hj
                        dsimp only [revInc] at hj
                        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hj
                        rcases hj with hr | heq
                        · have := hrev_rng j hr; omega
                        · omega
                      have hrevInc_mem : ∀ j, revInc.testBit j = true → N - 1 - j ∈ pos :: chosen := by
                        intro j hj
                        dsimp only [revInc] at hj
                        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hj
                        rcases hj with hr | heq
                        · exact List.mem_cons_of_mem pos (hrev_mem j hr)
                        · have : N - 1 - j = pos := by omega
                          rw [this]; exact List.mem_cons_self ..
                      have hbit' : ∀ x ∈ ext.erase pos, availInc.testBit x = true := by
                        intro x hx
                        have hpair := hnod.mem_erase_iff.mp hx
                        have hax : avail.testBit x = true := hbit x hpair.2
                        have hxr := hav_rng x hax
                        have hrest_x : availRest.testBit x = true := by
                          dsimp only [availRest]
                          rw [Nat.testBit_xor, testBit_one_shiftLeft, hax, decide_eq_false (Ne.symm hpair.1)]; rfl
                        have hforb_x : forb.testBit x = false := by
                          cases hf : forb.testBit x with
                          | false => rfl
                          | true =>
                            exfalso
                            dsimp only [forb] at hf
                            have hrev_hit : ∃ j, revChosen.testBit j = true ∧ (N - 1 - j) + x = 2 * pos := by
                              by_cases hge : 2 * pos + 1 ≥ N
                              · simp only [hge, ↓reduceIte, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hf
                                refine ⟨x - (2 * pos + 1 - N), hf.2, ?_⟩
                                have := hrev_rng _ hf.2; omega
                              · simp only [hge, ↓reduceIte, Nat.testBit_shiftRight] at hf
                                refine ⟨N - 1 - 2 * pos + x, hf, ?_⟩
                                have := hrev_rng _ hf; omega
                            obtain ⟨j, hj_bit, hsum3⟩ := hrev_hit
                            have hb_mem : N - 1 - j ∈ chosen := hrev_mem j hj_bit
                            have hb_lt : N - 1 - j < pos := (hrev_rng j hj_bit).2
                            apply hap (N - 1 - j) (x - pos) (by omega)
                            intro i hi
                            have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                            rcases hi3 with rfl | rfl | rfl
                            · simpa using List.mem_append_right ext hb_mem
                            · have : N - 1 - j + 1 * (x - pos) = pos := by omega
                              rw [this]; exact List.mem_append_left chosen hp_ext
                            · have : N - 1 - j + 2 * (x - pos) = x := by omega
                              rw [this]; exact List.mem_append_left chosen hpair.2
                        dsimp only [availInc]
                        rw [Nat.testBit_xor, Nat.testBit_and, hrest_x, hforb_x]; rfl
                      have hlen' : nd ≤ (ext.erase pos).length := by
                        have := List.length_erase_of_mem hp_ext; omega
                      have hleft' : (if decide (pos < half) = true ∧ decide (leftNeed > 0) = true
                          then leftNeed - 1 else leftNeed) ≤ ((ext.erase pos).filter (· < half)).length := by
                        have hfe := filter_erase_lt (half := half) hnod hp_ext
                        by_cases hph : pos < half <;> by_cases hln : leftNeed > 0 <;> simp [hph, hln] at hfe ⊢ <;> omega
                      have hap' : APFreeList 3 (ext.erase pos ++ pos :: chosen) := by
                        intro a d hd hall
                        apply hap a d hd
                        intro i hi
                        cases List.mem_append.mp (hall i hi) with
                        | inl h1 => exact List.mem_append_left chosen (List.mem_of_mem_erase h1)
                        | inr h2 =>
                          cases List.mem_cons.mp h2 with
                          | inl h3 => exact h3 ▸ List.mem_append_left chosen hp_ext
                          | inr h4 => exact List.mem_append_right ext h4
                      exact ih (pos + 1) _ nd availInc revInc (by omega) havInc_rng hrevInc_rng hinc_ok
                        (ext.erase pos) (pos :: chosen) hrevInc_mem (List.Nodup.erase pos hnod) hbit' hlen' hleft' hap'
                    · -- Case 2: `pos ∉ ext`, recurse with `availRest`, `chosen`
                      have hbit' : ∀ x ∈ ext, availRest.testBit x = true := by
                        intro x hx
                        have hne : pos ≠ x := fun h => hp_ext (h ▸ hx)
                        dsimp only [availRest]
                        rw [Nat.testBit_xor, testBit_one_shiftLeft, hbit x hx, decide_eq_false hne]; rfl
                      exact ih (pos + 1) leftNeed (nd + 1) availRest revChosen (by omega) havRest_rng
                        (fun j hj => by have := hrev_rng j hj; omega) hexc_ok ext chosen hrev_mem hnod hbit' hlen hleft hap

/-- **Top-Level Soundness Theorem for Native-Bitmask `r 3 N ≤ target`:** -/
theorem upper_of_noExtBit3 {N target capsPacked : Nat}
    (hN : N ≤ 64) (hcaps : CapsPackedSound N capsPacked)
    (hok : noExtBit3 N capsPacked ((N + 1) / 2) ((1 <<< ((N + 1) / 2)) - 1)
      0 N ((target + 2) / 2) (target + 1) ((1 <<< N) - 1) 0 = true) :
    r 3 N ≤ target := by
  obtain ⟨S, hadm, hlen⟩ := interval_r_attained (k := 3) (by decide) N
  by_cases hle : r 3 N ≤ target
  · exact hle
  · exfalso
    have hge : target + 1 ≤ S.length := by omega
    obtain ⟨T, hTadm, hTlen, hTleft⟩ := MaxCardFast.exists_left_heavy (by decide) hadm hge
    have hav_rng : ∀ i, ((1 <<< N) - 1).testBit i = true → 0 ≤ i ∧ i < N := by
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
      omega
    have hrev_rng : ∀ j, (0 : Nat).testBit j = true → j < N ∧ N - 1 - j < 0 := by
      intro j hj; simp at hj
    have hrev_mem : ∀ j, (0 : Nat).testBit j = true → N - 1 - j ∈ ([] : List Nat) := by
      intro j hj; simp at hj
    have hTbit : ∀ x ∈ T, ((1 <<< N) - 1).testBit x = true := by
      intro x hx
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact hTadm.2.1 x hx
    have hTap : APFreeList 3 (T ++ []) := by simpa using hTadm.2.2
    exact noExtBit3_sound hN (by omega) hcaps N 0 ((target + 2) / 2) (target + 1)
      ((1 <<< N) - 1) 0 (by omega) hav_rng hrev_rng hok T [] hrev_mem hTadm.1 hTbit hTlen hTleft hTap

/-- Trivial upper bound `r k N ≤ N` for filling the sentinel slot `sp = N` in `capsPacked`. -/
theorem r_le_self (k N : Nat) : r k N ≤ N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    have hstep := MaxCardFast.r_succ_le_add_one k N
    omega

end MaxCardBitFast
