import Neon4Erdos142.Exponent4GroupBound

/-!
# Sharp Infinite-Dimensional Dichotomy for `α_4(Z_4^n)` & `F_2`-Rank Obstruction (`n ≥ 4`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(axioms strictly within `[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of a pure algebraic
phase transition for 4-AP-free subsets of `Z_4^n`:

**Main Theorem (`z4Pow_sharp_dichotomy`):**
1. For EVERY `n ≥ 1`, every 4-distinct-term AP-free subset `S ⊆ Z_4^n` satisfies
     `subsetCard S ≤ 2 ^ (n - 1) * (2 ^ n + 1)`
   (direct consequence of `Exponent4GroupBound.exponent4_abelian_upper`, since `|Z_4^n| = 4^n`
   and `|Z_4^n[2]| = 2^n`).
2. For `n ∈ {1, 2, 3}`, equality IS attained:
     `α_4(Z_4^1) = 3`, `α_4(Z_4^2) = 10`, `α_4(Z_4^3) = 36`.
3. **Strict Rank Obstruction (`z4Pow_strict_drop_ge_4`)**:
   For **EVERY** `n ≥ 4` (all infinitely many dimensions `n = 4, 5, 6, ...`), equality
   STRICTLY FAILS:
     `∀ S, (Z4Pow n).AP4Free S → subsetCard S < 2 ^ (n - 1) * (2 ^ n + 1)`
   (i.e. `α_4(Z_4^n) ≤ 2 ^ (n - 1) * (2 ^ n + 1) - 1`, in particular `α_4(Z_4^4) ≤ 135`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Z4RankObstruction

open Order64Abelian Exponent4GroupBound

/-! ## Section 1. Clean Bitwise `Nat` & Mod-2 Inner Product Lemmas -/

private theorem bit_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  revert a b c; decide

private theorem bit_carry_assoc (v1 v2 v3 c1 c2 c3 : Bool) :
    xor (xor (xor (xor v1 v2) (c1 && c2)) v3) ((xor c1 c2) && c3) =
    xor (xor v1 (xor (xor v2 v3) (c2 && c3))) (c1 && (xor c2 c3)) := by
  revert v1 v2 v3 c1 c2 c3; decide

private theorem bit_xor_eq_false_iff (a b : Bool) : (xor a b = false) ↔ a = b := by
  revert a b; decide

private theorem bit_xor_cancel_right (a b c : Bool) (h : xor a c = xor b c) : a = b := by
  revert a b c h; decide

private theorem bit_xor_cancel_left (a b c : Bool) (h : xor c a = xor c b) : a = b := by
  revert a b c h; decide

private theorem bit_xor_reassoc4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d; decide

private theorem xor_self_cancel (a : Nat) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp

private theorem xor_assoc_nat (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]; exact bit_xor_assoc _ _ _

private theorem xor_reassoc4_nat (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]; exact bit_xor_reassoc4 _ _ _ _

private theorem xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun z => z.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    exact (bit_xor_eq_false_iff _ _).mp hi
  · rintro rfl; exact xor_self_cancel a

private theorem xor_cancel_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun z => z.testBit i) h
  simp only [Nat.testBit_xor] at hi
  exact bit_xor_cancel_right _ _ _ hi

private theorem xor_cancel_left {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun z => z.testBit i) h
  simp only [Nat.testBit_xor] at hi
  exact bit_xor_cancel_left _ _ _ hi

private theorem xor_cancel_invol (a d : Nat) : (a ^^^ d) ^^^ d = a := by
  rw [xor_assoc_nat, xor_self_cancel, Nat.xor_zero]

private theorem xor_cancel_invol_left (a d : Nat) : d ^^^ (d ^^^ a) = a := by
  rw [← xor_assoc_nat, xor_self_cancel, Nat.zero_xor]

/-- Exact mod-2 dot product `⟨a, b⟩ = ⊕_{i < n} (a_i ∧ b_i)`. -/
def parityDot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => xor (parityDot k a b) (a.testBit k && b.testBit k)

theorem parityDot_zero_right (n a : Nat) : parityDot n a 0 = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [parityDot, ih]

theorem parityDot_zero_left (n b : Nat) : parityDot n 0 b = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [parityDot, ih]

theorem parityDot_comm (n a b : Nat) : parityDot n a b = parityDot n b a := by
  induction n with
  | zero => rfl
  | succ k ih => simp [parityDot, ih, Bool.and_comm]

theorem parityDot_xor_right (n a b c : Nat) :
    parityDot n a (b ^^^ c) = xor (parityDot n a b) (parityDot n a c) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [parityDot, ih, Nat.testBit_xor]
    have hbit : ∀ p q r s t : Bool,
        xor (xor p q) (r && xor s t) = xor (xor p (r && s)) (xor q (r && t)) := by
      decide
    exact hbit _ _ _ _ _

theorem parityDot_xor_left (n a b c : Nat) :
    parityDot n (a ^^^ b) c = xor (parityDot n a c) (parityDot n b c) := by
  rw [parityDot_comm, parityDot_xor_right, parityDot_comm n c a, parityDot_comm n c b]

/-- Build an `n`-bit mask from a Boolean predicate `f : Nat → Bool` on `[0, n)`. -/
def bitMask (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bitMask f k ||| (if f k then 1 <<< k else 0)

theorem testBit_shiftLeft_one (k i : Nat) : (1 <<< k).testBit i = decide (i = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i = k
  · subst h; simp
  · by_cases hle : k ≤ i
    · cases hd : i - k with
      | zero => omega
      | succ d => simp [hle, h, Nat.testBit_succ]
    · simp [hle, h]

theorem bitMask_testBit (f : Nat → Bool) (n i : Nat) :
    (bitMask f n).testBit i = if i < n then f i else false := by
  induction n with
  | zero => simp [bitMask]
  | succ k ih =>
    simp only [bitMask, Nat.testBit_or, ih]
    by_cases hi : i = k
    · subst hi
      have hlt : ¬ i < i := Nat.lt_irrefl i
      have hlt1 : i < i + 1 := Nat.lt_succ_self i
      simp only [hlt, hlt1, ↓reduceIte, Bool.false_or]
      cases f i <;> simp
    · have hne : (1 <<< k).testBit i = false := by rw [testBit_shiftLeft_one]; simp [hi]
      have hite : (if f k = true then 1 <<< k else 0).testBit i = false := by
        cases f k <;> simp [hne]
      rw [hite, Bool.or_false]
      by_cases hik : i < k
      · simp [hik, show i < k + 1 by omega]
      · simp [hik, show ¬ i < k + 1 by omega]

theorem bitMask_lt (f : Nat → Bool) (n : Nat) : bitMask f n < 2 ^ n := by
  induction n with
  | zero => simp [bitMask]
  | succ k ih =>
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hlt1 : bitMask f k < 2 ^ (k + 1) :=
      Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : (if f k = true then 1 <<< k else 0) < 2 ^ (k + 1) := by
      cases f k
      · simp [Nat.pow_pos (by decide : 0 < 2)]
      · simp only [↓reduceIte, hpow]
        exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    exact Nat.or_lt_two_pow hlt1 hlt2

theorem testBit_eq_false_of_lt_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx hpow
  rw [Nat.div_eq_of_lt hlt]
  decide

/-- Every Boolean homomorphism `χ : Nat → Bool` on `x < 2^n` equals `parityDot n (bitMask (fun i => χ (2^i)) n) x`! -/
theorem hom_eq_parityDot (n : Nat) (χ : Nat → Bool)
    (h0 : χ 0 = false)
    (hxor : ∀ x y, x < 2 ^ n → y < 2 ^ n → χ (x ^^^ y) = xor (χ x) (χ y)) :
    ∀ x, x < 2 ^ n → χ x = parityDot n (bitMask (fun i => χ (1 <<< i)) n) x := by
  suffices hsub : ∀ k, k ≤ n → ∀ x, x < 2 ^ k →
      χ x = parityDot k (bitMask (fun i => χ (1 <<< i)) n) x by
    exact hsub n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; exact h0
  | succ k ih =>
    intro hk x hx
    let lo := x % 2 ^ k
    have hlo_lt : lo < 2 ^ k := Nat.mod_lt x (Nat.pow_pos (by decide))
    have hlo_ltn : lo < 2 ^ n := Nat.lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hpowk : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpowk_ltn : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
    have hbit_lo : ∀ i, lo.testBit i = if i < k then x.testBit i else false := by
      intro i; dsimp only [lo]; rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < k <;> simp [hi]
    have hdot_lo : parityDot k (bitMask (fun i => χ (1 <<< i)) n) lo =
                   parityDot k (bitMask (fun i => χ (1 <<< i)) n) x := by
      suffices ∀ m, m ≤ k →
          parityDot m (bitMask (fun i => χ (1 <<< i)) n) lo =
          parityDot m (bitMask (fun i => χ (1 <<< i)) n) x from this k (Nat.le_refl k)
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm; simp only [parityDot, ihm (by omega), hbit_lo m, show m < k by omega, ↓reduceIte]
    have hmask_k : (bitMask (fun i => χ (1 <<< i)) n).testBit k = χ (2 ^ k) := by
      simp only [bitMask_testBit, show k < n by omega, ↓reduceIte, hpowk]
    simp only [parityDot, ← hdot_lo, ← ih (by omega) lo hlo_lt, hmask_k]
    cases hxk : x.testBit k
    · have hxlo : x = lo := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [hbit_lo i]
        by_cases hi : i < k
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          by_cases heq : i = k
          · subst heq; exact hxk
          · exact testBit_eq_false_of_lt_pow hx (by omega)
      rw [hxlo]; simp
    · have hx_xor : x = lo ^^^ 2 ^ k := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, hbit_lo i, ← hpowk, testBit_shiftLeft_one]
        by_cases hi : i < k
        · simp [hi, show i ≠ k by omega]
        · by_cases heq : i = k
          · subst heq; simp [hxk]
          · simp only [hi, heq, ↓reduceIte, decide_false, Bool.xor_false]
            exact testBit_eq_false_of_lt_pow hx (by omega)
      rw [hx_xor, hxor lo (2 ^ k) hlo_ltn hpowk_ltn]; simp

/-! ## Section 2. Pure `F_2`-Rank Pigeonhole Obstruction (`∀ n ≥ 4`) -/

/-- Finite pigeonhole principle (`m < k → ∀ f : Fin k → Fin m, ∃ i ≠ j, f i = f j`), zero Mathlib. -/
theorem finite_pigeonhole {k m : Nat} (hlt : m < k) (f : Fin k → Fin m) :
    ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
  have hnotnd : ¬ ((List.finRange k).map f).Nodup := by
    intro hnd
    have hsub : (List.finRange k).map f ⊆ List.finRange m := fun _ _ => List.mem_finRange _
    have hle := hnd.length_le_of_subset hsub
    simp at hle; omega
  have hdup : ∀ l : List (Fin k), l.Nodup → ¬ (l.map f).Nodup →
      ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
    intro l; induction l with
    | nil => intro _ h; exact absurd List.nodup_nil h
    | cons a as ih =>
      intro hnd hnot
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons] at hnot
      by_cases hm : f a ∈ as.map f
      · obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
        exact ⟨a, b, fun heq => hnd.1 (heq ▸ hb), hba.symm⟩
      · exact ih hnd.2 (fun hnd' => hnot ⟨hm, hnd'⟩)
  exact hdup (List.finRange k) (List.nodup_finRange k) hnotnd

/-- Arithmetic bound: for every `n ≥ 4`, `2 * n < 2 ^ n - 2`. -/
theorem two_mul_lt_pow_sub_two {n : Nat} (hn : 4 ≤ n) : 2 * n < 2 ^ n - 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 3
    · subst hm; decide
    · have hrec := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- XOR fold over bits `j ∈ [0, len)` of mask `M`, mapping bit `j` to `val (j + 2)`. -/
def xorSumMask (val : Nat → Nat) (M : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => xorSumMask val M len ^^^ (if M.testBit len then val (len + 2) else 0)

/-- Parity (mod 2 popcount) of the low `len` bits of `M`. -/
def popParity (M : Nat) : Nat → Bool
  | 0 => false
  | len + 1 => xor (popParity M len) (M.testBit len)

theorem xorSumMask_lt (n : Nat) (val : Nat → Nat) (hval : ∀ c, 2 ≤ c → c < 2 ^ n → val c < 2 ^ n)
    (M : Nat) : ∀ len, len + 2 ≤ 2 ^ n → xorSumMask val M len < 2 ^ n := by
  intro len; induction len with
  | zero => intro _; simp [xorSumMask]; exact Nat.pow_pos (by decide)
  | succ l ih =>
    intro hl; simp only [xorSumMask]
    have h1 := ih (by omega)
    cases M.testBit l
    · simpa using h1
    · simp only [↓reduceIte]
      exact Nat.xor_lt_two_pow h1 (hval (l + 2) (by omega) (by omega))

theorem xorSumMask_xor (val : Nat → Nat) (M1 M2 : Nat) :
    ∀ len, xorSumMask val (M1 ^^^ M2) len = xorSumMask val M1 len ^^^ xorSumMask val M2 len := by
  intro len; induction len with
  | zero => simp [xorSumMask]
  | succ l ih =>
    simp only [xorSumMask, ih, Nat.testBit_xor]
    rw [xor_reassoc4_nat]
    congr 1
    cases M1.testBit l <;> cases M2.testBit l <;> simp

theorem exists_bit_of_ne_zero {M len : Nat} (hM : M < 2 ^ len) (hne : M ≠ 0) :
    ∃ j, j < len ∧ M.testBit j = true := by
  induction len generalizing M with
  | zero => simp at hM; omega
  | succ l ih =>
    by_cases htop : M.testBit l = true
    · exact ⟨l, Nat.lt_succ_self l, htop⟩
    · have htopF : M.testBit l = false := by cases h : M.testBit l <;> simp_all
      have hlt : M < 2 ^ l := by
        have hlt2 : M / 2 ^ l < 2 := by
          rw [Nat.pow_succ] at hM
          exact Nat.div_lt_of_lt_mul hM
        have hmod : (M / 2 ^ l) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at htopF
          simp at htopF; omega
        have hdiv : M / 2 ^ l = 0 := by
          generalize M / 2 ^ l = q at hlt2 hmod ⊢
          omega
        exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp hdiv
      obtain ⟨j, hj, hbit⟩ := ih hlt hne
      exact ⟨j, by omega, hbit⟩

/-- **KEY `F_2`-RANK OBSTRUCTION THEOREM (`no_skew_tournament_ge_4`)**:
    For EVERY `n ≥ 4`, there is NO map `a : Nat → Nat` on `{1, ..., 2^n - 1}` with `a c < 2^n`
    and `⟨a_{c1}, c2⟩ ⊕ ⟨a_{c2}, c1⟩ = 1` for all `c1 ≠ c2`. -/
theorem no_skew_tournament_ge_4 {n : Nat} (hn : 4 ≤ n) (a : Nat → Nat)
    (ha_lt : ∀ c, 1 ≤ c → c < 2 ^ n → a c < 2 ^ n)
    (htourn : ∀ c1 c2, 1 ≤ c1 → c1 < 2 ^ n → 1 ≤ c2 → c2 < 2 ^ n → c1 ≠ c2 →
      xor (parityDot n (a c1) c2) (parityDot n (a c2) c1) = true) : False := by
  let len := 2 ^ n - 2
  have hlen_gt : 2 * n < len := two_mul_lt_pow_sub_two hn
  have hpow_lt : 2 ^ (2 * n) < 2 ^ len := Nat.pow_lt_pow_right (by decide) hlen_gt
  let sumC := fun M => xorSumMask id M len
  let sumA := fun M => xorSumMask a M len
  have hsumC_lt : ∀ M, sumC M < 2 ^ n := fun M =>
    xorSumMask_lt n id (fun c _ hc => hc) M len (by dsimp [len]; omega)
  have hsumA_lt : ∀ M, sumA M < 2 ^ n := fun M =>
    xorSumMask_lt n a (fun c hc1 hc2 => ha_lt c (by omega) hc2) M len (by dsimp [len]; omega)
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]
  let T : Fin (2 ^ len) → Fin (2 ^ (2 * n)) := fun M =>
    ⟨sumC M.val + 2 ^ n * sumA M.val, by
      rw [h2n]
      have h1 := hsumC_lt M.val
      have h2 := hsumA_lt M.val
      have hm : (sumA M.val + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h2
      rw [Nat.succ_mul, Nat.mul_comm (sumA M.val)] at hm
      omega⟩
  obtain ⟨M1, M2, hne, hTeq⟩ := finite_pigeonhole hpow_lt T
  have hvalEq := congrArg Fin.val hTeq
  dsimp only [T] at hvalEq
  have hCeq : xorSumMask id M1.val len = xorSumMask id M2.val len := by
    have h1 := hsumC_lt M1.val; have h2 := hsumC_lt M2.val
    have hmod1 : (sumC M1.val + 2 ^ n * sumA M1.val) % 2 ^ n = sumC M1.val := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hmod2 : (sumC M2.val + 2 ^ n * sumA M2.val) % 2 ^ n = sumC M2.val := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    change sumC M1.val = sumC M2.val
    rw [← hmod1, hvalEq, hmod2]
  have hAeq : xorSumMask a M1.val len = xorSumMask a M2.val len := by
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hCeq' : sumC M1.val = sumC M2.val := hCeq
    have hmul : 2 ^ n * sumA M1.val = 2 ^ n * sumA M2.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  let Δ := M1.val ^^^ M2.val
  have hΔ_lt : Δ < 2 ^ len := Nat.xor_lt_two_pow M1.isLt M2.isLt
  have hΔ_ne0 : Δ ≠ 0 := fun hz => hne (Fin.ext (xor_eq_zero_iff.mp hz))
  have hC0 : xorSumMask id Δ len = 0 := by rw [xorSumMask_xor, hCeq, xor_self_cancel]
  have hA0 : xorSumMask a Δ len = 0 := by rw [xorSumMask_xor, hAeq, xor_self_cancel]
  have heval : ∀ x, 1 ≤ x → x < 2 ^ n →
      ∀ m, m ≤ len →
        xor (parityDot n (xorSumMask a Δ m) x) (parityDot n (a x) (xorSumMask id Δ m)) =
        if 2 ≤ x ∧ x < m + 2 ∧ Δ.testBit (x - 2) = true
        then !(popParity Δ m) else popParity Δ m := by
    intro x hx1 hxn m
    induction m with
    | zero =>
      intro _
      have hnot : ¬ (2 ≤ x ∧ x < 0 + 2 ∧ Δ.testBit (x - 2) = true) := by omega
      simp [xorSumMask, parityDot_zero_left, parityDot_zero_right, popParity, hnot]
    | succ l ih =>
      intro hl
      have hrec := ih (by omega)
      simp only [xorSumMask, parityDot_xor_left, parityDot_xor_right, popParity]
      rw [bit_xor_reassoc4, hrec]
      cases hbl : Δ.testBit l
      · simp only [Bool.false_eq_true, ↓reduceIte, parityDot_zero_left, parityDot_zero_right,
          Bool.xor_false]
        by_cases hcase : x = l + 2
        · subst hcase
          simp [show l + 2 - 2 = l by omega, hbl]
        · have hiff : (2 ≤ x ∧ x < l + 1 + 2 ∧ Δ.testBit (x - 2) = true) ↔
                      (2 ≤ x ∧ x < l + 2 ∧ Δ.testBit (x - 2) = true) := by
            constructor
            · rintro ⟨h2, hlt, hb⟩; exact ⟨h2, by omega, hb⟩
            · rintro ⟨h2, hlt, hb⟩; exact ⟨h2, by omega, hb⟩
          simp [hiff]
      · simp only [↓reduceIte, id_eq]
        by_cases hcase : x = l + 2
        · subst hcase
          have hsub : l + 2 - 2 = l := by omega
          have hltF : ¬ (l + 2 < l + 2) := Nat.lt_irrefl _
          have hltT : l + 2 < l + 1 + 2 := by omega
          have hself : xor (parityDot n (a (l + 2)) (l + 2)) (parityDot n (a (l + 2)) (l + 2)) = false := by
            cases parityDot n (a (l + 2)) (l + 2) <;> rfl
          simp only [hself, hltF, hltT, hsub, hbl, Bool.xor_false, Bool.xor_true,
            false_and, and_false, ↓reduceIte, show 2 ≤ l + 2 by omega, true_and]
          cases popParity Δ l <;> rfl
        · have hpair : xor (parityDot n (a (l + 2)) x) (parityDot n (a x) (l + 2)) = true :=
            htourn (l + 2) x (by omega) (by dsimp [len] at hl; omega) hx1 hxn (fun h => hcase h.symm)
          have hiff : (2 ≤ x ∧ x < l + 1 + 2 ∧ Δ.testBit (x - 2) = true) ↔
                      (2 ≤ x ∧ x < l + 2 ∧ Δ.testBit (x - 2) = true) := by
            constructor
            · rintro ⟨h2, hlt, hb⟩; exact ⟨h2, by omega, hb⟩
            · rintro ⟨h2, hlt, hb⟩; exact ⟨h2, by omega, hb⟩
          rw [hpair]
          simp only [hiff]
          by_cases hc : 2 ≤ x ∧ x < l + 2 ∧ Δ.testBit (x - 2) = true
          · simp only [hc]; cases popParity Δ l <;> rfl
          · simp only [hc, ↓reduceIte]
  have h1 := heval 1 (by decide) (by have := two_mul_lt_pow_sub_two hn; omega) len (Nat.le_refl _)
  rw [hA0, hC0, parityDot_zero_left, parityDot_zero_right] at h1
  have hpopF : popParity Δ len = false := by
    have hnot : ¬ (2 ≤ 1 ∧ 1 < len + 2 ∧ Δ.testBit (1 - 2) = true) := by omega
    simp only [Bool.false_xor, hnot, ↓reduceIte] at h1
    exact h1.symm
  obtain ⟨j, hj_lt, hj_bit⟩ := exists_bit_of_ne_zero hΔ_lt hΔ_ne0
  have h2 := heval (j + 2) (by omega) (by dsimp [len] at hj_lt; omega) len (Nat.le_refl _)
  rw [hA0, hC0, parityDot_zero_left, parityDot_zero_right] at h2
  have hcond : 2 ≤ j + 2 ∧ j + 2 < len + 2 ∧ Δ.testBit (j + 2 - 2) = true := by
    refine ⟨by omega, by omega, ?_⟩
    simpa [show j + 2 - 2 = j by omega] using hj_bit
  simp only [Bool.false_xor, hcond, hpopF] at h2
  cases h2

/-! ## Section 3. Explicit Carry-Bit Group `Z4Pow n` (`FinGroup (2^n * 2^n)`) -/

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private def z4C (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val / 2 ^ n
private def z4V (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val % 2 ^ n

private theorem z4C_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4C n x < 2 ^ n :=
  Nat.div_lt_of_lt_mul x.isLt

private theorem z4V_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4V n x < 2 ^ n :=
  Nat.mod_lt _ (pow2_pos n)

private def z4Pack (n : Nat) (c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) : Fin (2 ^ n * 2 ^ n) :=
  ⟨c * 2 ^ n + v, by
    have hm : (c + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hm
    omega⟩

private theorem z4Pack_ext {n c1 v1 c2 v2 : Nat} {hc1 : c1 < 2 ^ n} {hv1 : v1 < 2 ^ n}
    {hc2 : c2 < 2 ^ n} {hv2 : v2 < 2 ^ n} (hc : c1 = c2) (hv : v1 = v2) :
    z4Pack n c1 v1 hc1 hv1 = z4Pack n c2 v2 hc2 hv2 := by
  apply Fin.ext; dsimp only [z4Pack]; rw [hc, hv]

private theorem z4C_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4C n (z4Pack n c v hc hv) = c := by
  dsimp only [z4C, z4Pack]
  rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos n), Nat.div_eq_of_lt hv, Nat.add_zero]

private theorem z4V_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4V n (z4Pack n c v hc hv) = v := by
  dsimp only [z4V, z4Pack]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private theorem z4Pack_eta (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) :
    z4Pack n (z4C n x) (z4V n x) (z4C_lt n x) (z4V_lt n x) = x := by
  apply Fin.ext
  change x.val / 2 ^ n * 2 ^ n + x.val % 2 ^ n = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem land_lt_two_pow {a b n : Nat} (ha : a < 2 ^ n) : a &&& b < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

/-- Carry-bit representation of `Z_4^n` on `Fin (2^n * 2^n)`. -/
def Z4Pow (n : Nat) : FinGroup (2 ^ n * 2 ^ n) where
  mul a b :=
    z4Pack n (z4C n a ^^^ z4C n b)
      (z4V n a ^^^ z4V n b ^^^ (z4C n a &&& z4C n b))
      (Nat.xor_lt_two_pow (z4C_lt n a) (z4C_lt n b))
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (z4V_lt n a) (z4V_lt n b))
        (land_lt_two_pow (z4C_lt n a)))
  one := z4Pack n 0 0 (pow2_pos n) (pow2_pos n)
  inv a :=
    z4Pack n (z4C n a) (z4V n a ^^^ z4C n a) (z4C_lt n a)
      (Nat.xor_lt_two_pow (z4V_lt n a) (z4C_lt n a))
  mul_assoc a b c := by
    apply z4Pack_ext
    · rw [z4C_pack, z4C_pack]; exact xor_assoc_nat _ _ _
    · rw [z4C_pack, z4V_pack, z4C_pack, z4V_pack]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and]
      exact bit_carry_assoc _ _ _ _ _ _
  one_mul a := by
    rw [← z4Pack_eta n a]
    apply z4Pack_ext
    · rw [z4C_pack, z4C_pack, Nat.zero_xor]
    · rw [z4C_pack, z4V_pack, z4V_pack, Nat.zero_xor, Nat.zero_and, Nat.xor_zero]
  mul_one a := by
    rw [← z4Pack_eta n a]
    apply z4Pack_ext
    · rw [z4C_pack, z4C_pack, Nat.xor_zero]
    · rw [z4C_pack, z4C_pack, z4V_pack, z4V_pack, Nat.xor_zero, Nat.and_zero, Nat.xor_zero]
  inv_mul a := by
    apply z4Pack_ext
    · rw [z4C_pack, xor_self_cancel]
    · rw [z4C_pack, z4V_pack]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
      cases (z4V n a).testBit i <;> cases (z4C n a).testBit i <;> rfl
  mul_inv a := by
    apply z4Pack_ext
    · rw [z4C_pack, xor_self_cancel]
    · rw [z4C_pack, z4V_pack]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
      cases (z4V n a).testBit i <;> cases (z4C n a).testBit i <;> rfl

private theorem z4Pow_mul_pack (n c1 v1 c2 v2 : Nat)
    (hc1 : c1 < 2 ^ n) (hv1 : v1 < 2 ^ n) (hc2 : c2 < 2 ^ n) (hv2 : v2 < 2 ^ n) :
    (Z4Pow n).mul (z4Pack n c1 v1 hc1 hv1) (z4Pack n c2 v2 hc2 hv2) =
      z4Pack n (c1 ^^^ c2) (v1 ^^^ v2 ^^^ (c1 &&& c2))
        (Nat.xor_lt_two_pow hc1 hc2)
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv1 hv2) (land_lt_two_pow hc1)) := by
  dsimp only [Z4Pow]
  apply z4Pack_ext
  · rw [z4C_pack, z4C_pack]
  · rw [z4C_pack, z4C_pack, z4V_pack, z4V_pack]

theorem z4Pow_comm (n : Nat) (a b : Fin (2 ^ n * 2 ^ n)) :
    (Z4Pow n).mul a b = (Z4Pow n).mul b a := by
  dsimp only [Z4Pow]
  apply z4Pack_ext
  · exact Nat.xor_comm _ _
  · rw [Nat.xor_comm (z4V n a), Nat.and_comm (z4C n a)]

theorem z4Pow_sq (n : Nat) (a : Fin (2 ^ n * 2 ^ n)) :
    (Z4Pow n).mul a a = z4Pack n 0 (z4C n a) (pow2_pos n) (z4C_lt n a) := by
  dsimp only [Z4Pow]
  apply z4Pack_ext
  · exact xor_self_cancel _
  · apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and]
    cases (z4V n a).testBit i <;> cases (z4C n a).testBit i <;> rfl

theorem z4Pow_exp4 (n : Nat) (g : Fin (2 ^ n * 2 ^ n)) :
    (Z4Pow n).mul ((Z4Pow n).mul ((Z4Pow n).mul g g) g) g = (Z4Pow n).one := by
  rw [(Z4Pow n).mul_assoc ((Z4Pow n).mul g g) g g, z4Pow_sq, z4Pow_sq]
  dsimp only [Z4Pow]
  apply z4Pack_ext
  · rfl
  · rw [z4C_pack]

/-! ## Section 4. Half-Cube Hyperplane Characterization -/

/-- The slice `A_c : Fin (2^n) → Bool` of `S` on fiber `c < 2^n`. -/
def sliceAt (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) (c : Fin (2 ^ n)) : Fin (2 ^ n) → Bool :=
  fun v => S (z4Pack n c.val v.val c.isLt v.isLt)

/-- Boolean test whether `A : Fin (2^n) → Bool` avoids every `d`-pair `{v, v ⊕ d}`. -/
def avoidsDir (n : Nat) (A : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n)) : Bool :=
  (List.finRange (2 ^ n)).all fun v =>
    !(A v && A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩)

/-- Boolean test whether `g` stabilizes `A` (`∀ v, A (v ⊕ g) = A v`). -/
def stabsDir (n : Nat) (A : Fin (2 ^ n) → Bool) (g : Fin (2 ^ n)) : Bool :=
  (List.finRange (2 ^ n)).all fun v =>
    A ⟨v.val ^^^ g.val, Nat.xor_lt_two_pow v.isLt g.isLt⟩ == A v

private theorem xor_bij_fin (n : Nat) (d : Fin (2 ^ n)) :
    let f : Fin (2 ^ n) → Fin (2 ^ n) := fun v => ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
    (∀ x, f (f x) = x) ∧ (∀ x y, f x = f y → x = y) :=
  ⟨fun x => Fin.ext (xor_cancel_invol x.val d.val),
   fun _ _ h => Fin.ext (xor_cancel_right (congrArg Fin.val h))⟩

private theorem nodup_filter_z4 {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l; induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h; rw [List.nodup_cons] at h; simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_map_inj_z4 {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l; induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

/-- If `2 * |A| = 2^n` and `avoidsDir n A d = true`, then `A (v ⊕ d) = !(A v)` for every `v`. -/
theorem avoidsDir_complement {n : Nat} (A : Fin (2 ^ n) → Bool)
    (hcard : 2 * subsetCard A = 2 ^ n) (d : Fin (2 ^ n))
    (hav : avoidsDir n A d = true) :
    ∀ v : Fin (2 ^ n), A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ = !(A v) := by
  let f : Fin (2 ^ n) → Fin (2 ^ n) := fun v => ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
  have hbij := xor_bij_fin n d
  have hnd1 : ((List.finRange (2 ^ n)).map f).Nodup :=
    nodup_map_inj_z4 hbij.2 _ (List.nodup_finRange (2 ^ n))
  have hperm : ((List.finRange (2 ^ n)).map f).Perm (List.finRange (2 ^ n)) :=
    (List.perm_ext_iff_of_nodup hnd1 (List.nodup_finRange (2 ^ n))).mpr fun y =>
      ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨f y, List.mem_finRange _, hbij.1 y⟩⟩
  have hcardF : ((List.finRange (2 ^ n)).filter (fun v => A (f v))).length = subsetCard A := by
    have hlen := (hperm.filter A).length_eq
    rw [List.filter_map, List.length_map] at hlen
    exact hlen
  have hnoBoth : ∀ v : Fin (2 ^ n), ¬ (A v = true ∧ A (f v) = true) := by
    intro v ⟨h1, h2⟩
    have hv := List.all_eq_true.mp hav v (List.mem_finRange v)
    simp [f, h1, h2] at hv
  have hnotBothFalse : ∀ l : List (Fin (2 ^ n)),
      (∀ v ∈ l, ¬ (A v = true ∧ A (f v) = true)) →
      (l.filter A).length + (l.filter (fun v => A (f v))).length ≤ l.length ∧
      ((∃ v ∈ l, A v = false ∧ A (f v) = false) →
        (l.filter A).length + (l.filter (fun v => A (f v))).length < l.length) := by
    intro l; induction l with
    | nil => intro _; refine ⟨by simp, ?_⟩; rintro ⟨_, hm, _⟩; cases hm
    | cons a as ih =>
      intro hno
      have hrec := ih (fun v hv => hno v (List.mem_cons_of_mem a hv))
      have ha := hno a List.mem_cons_self
      simp only [List.filter_cons, List.length_cons]
      constructor
      · cases h1 : A a <;> cases h2 : A (f a)
        · simp; omega
        · simp; omega
        · simp; omega
        · exact absurd ⟨h1, h2⟩ ha
      · rintro ⟨v, hv, hv1, hv2⟩
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; simp [hv1, hv2]; omega
        | inr hmem =>
          have hlt := hrec.2 ⟨v, hmem, hv1, hv2⟩
          cases h1 : A a <;> cases h2 : A (f a)
          · simp; omega
          · simp; omega
          · simp; omega
          · exact absurd ⟨h1, h2⟩ ha
  intro v
  cases h1 : A v <;> cases h2 : A (f v)
  · exfalso
    have hlt := (hnotBothFalse (List.finRange (2 ^ n)) (fun w _ => hnoBoth w)).2
      ⟨v, List.mem_finRange v, h1, h2⟩
    rw [hcardF, List.length_finRange] at hlt
    change subsetCard A + subsetCard A < 2 ^ n at hlt
    omega
  · rfl
  · rfl
  · exact absurd ⟨h1, h2⟩ (hnoBoth v)

/-- If `A` has no `d`-pair (`avoidsDir n A d = true`), then `2 * subsetCard A ≤ 2^n`. -/
theorem card_le_half_of_avoids {n : Nat} (A : Fin (2 ^ n) → Bool)
    (d : Fin (2 ^ n)) (hav : avoidsDir n A d = true) :
    2 * subsetCard A ≤ 2 ^ n := by
  let f : Fin (2 ^ n) → Fin (2 ^ n) := fun v => ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
  have hbij := xor_bij_fin n d
  have hperm : ((List.finRange (2 ^ n)).map f).Perm (List.finRange (2 ^ n)) :=
    (List.perm_ext_iff_of_nodup (nodup_map_inj_z4 hbij.2 _ (List.nodup_finRange _)) (List.nodup_finRange _)).mpr
      fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨f y, List.mem_finRange _, hbij.1 y⟩⟩
  have hcardF : ((List.finRange (2 ^ n)).filter (fun v => A (f v))).length = subsetCard A := by
    have := (hperm.filter A).length_eq; rw [List.filter_map, List.length_map] at this; exact this
  have hno : ∀ v : Fin (2 ^ n), ¬ (A v = true ∧ A (f v) = true) := by
    intro v ⟨h1, h2⟩
    have hv := List.all_eq_true.mp hav v (List.mem_finRange v)
    simp [f, h1, h2] at hv
  have hsum_le : ∀ l : List (Fin (2 ^ n)),
      (l.filter A).length + (l.filter (fun v => A (f v))).length ≤ l.length := by
    intro l; induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.filter_cons, List.length_cons]
      cases h1 : A u <;> cases h2 : A (f u)
      · simp; omega
      · simp; omega
      · simp; omega
      · exact absurd ⟨h1, h2⟩ (hno u)
  have hb := hsum_le (List.finRange (2 ^ n))
  rw [hcardF, List.length_finRange] at hb
  change subsetCard A + subsetCard A ≤ 2 ^ n at hb
  omega

/-- Exact count of avoided directions `|H(A)| ≤ |Stab(A)| ≤ |A| = 2^(n-1)`, and equality
    forces `d ↦ avoidsDir n A d` to be a linear homomorphism `F_2^n → Bool`. -/
theorem avoids_card_le_and_hom {n : Nat} (hn : 1 ≤ n) (A : Fin (2 ^ n) → Bool)
    (hcard : 2 * subsetCard A = 2 ^ n)
    (d0 : Fin (2 ^ n)) (hd0 : avoidsDir n A d0 = true) :
    subsetCard (avoidsDir n A) ≤ subsetCard A ∧
    (subsetCard (avoidsDir n A) = subsetCard A →
      ∀ x y : Fin (2 ^ n),
        avoidsDir n A ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ =
          xor (avoidsDir n A x) (avoidsDir n A y)) := by
  have hcomp : ∀ d, avoidsDir n A d = true →
      ∀ v : Fin (2 ^ n), A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ = !(A v) :=
    fun d hd => avoidsDir_complement A hcard d hd
  have hcomp0 := hcomp d0 hd0
  have hav_iff_stab : ∀ d : Fin (2 ^ n),
      avoidsDir n A d = stabsDir n A ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩ := by
    intro d
    cases hav : avoidsDir n A d
    · symm
      cases hs : stabsDir n A ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩
      · rfl
      · exfalso
        have hst : ∀ v : Fin (2 ^ n),
            A ⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ = A v :=
          fun v => beq_iff_eq.mp (List.all_eq_true.mp hs v (List.mem_finRange v))
        have havTrue : avoidsDir n A d = true := by
          unfold avoidsDir; rw [List.all_eq_true]; intro v _
          have h1 := hcomp0 ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
          have heq : (⟨(v.val ^^^ d.val) ^^^ d0.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt d.isLt) d0.isLt⟩ : Fin (2 ^ n)) =
                     ⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ :=
            Fin.ext (xor_assoc_nat v.val d.val d0.val)
          rw [heq, hst v] at h1
          cases hAv : A v <;> simp_all
        rw [havTrue] at hav; cases hav
    · symm
      unfold stabsDir; rw [List.all_eq_true]; intro v _
      rw [beq_iff_eq]
      have h1 := hcomp d hav v
      have h2 := hcomp0 ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
      have heq : (⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ : Fin (2 ^ n)) =
                 ⟨(v.val ^^^ d.val) ^^^ d0.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt d.isLt) d0.isLt⟩ :=
        Fin.ext (xor_assoc_nat v.val d.val d0.val).symm
      rw [heq, h2, h1]; cases A v <;> rfl
  have hbij0 := xor_bij_fin n d0
  let shift0 : Fin (2 ^ n) → Fin (2 ^ n) := fun d => ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩
  have hperm0 : ((List.finRange (2 ^ n)).map shift0).Perm (List.finRange (2 ^ n)) :=
    (List.perm_ext_iff_of_nodup (nodup_map_inj_z4 hbij0.2 _ (List.nodup_finRange _)) (List.nodup_finRange _)).mpr
      fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨shift0 y, List.mem_finRange _, hbij0.1 y⟩⟩
  have hcardEq : subsetCard (avoidsDir n A) = subsetCard (stabsDir n A) := by
    have h1 := (hperm0.filter (stabsDir n A)).length_eq
    rw [List.filter_map, List.length_map] at h1
    change ((List.finRange (2 ^ n)).filter (fun d => stabsDir n A (shift0 d))).length =
           subsetCard (stabsDir n A) at h1
    have hcongr : (List.finRange (2 ^ n)).filter (fun d => stabsDir n A (shift0 d)) =
                  (List.finRange (2 ^ n)).filter (avoidsDir n A) := by
      apply List.filter_congr; intro d _; exact (hav_iff_stab d).symm
    rw [hcongr] at h1
    exact h1
  have hposA : 0 < subsetCard A := by
    have h2 : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hn
      simpa using this
    omega
  have hneA : (List.finRange (2 ^ n)).filter A ≠ [] := by
    intro h; unfold subsetCard at hposA; rw [h] at hposA; simp at hposA
  cases hfiltA : (List.finRange (2 ^ n)).filter A with
  | nil => exact absurd hfiltA hneA
  | cons x0 _ =>
    have hx0 : A x0 = true := (List.mem_filter.mp (by rw [hfiltA]; exact List.mem_cons_self)).2
    let shiftX : Fin (2 ^ n) → Fin (2 ^ n) := fun g => ⟨x0.val ^^^ g.val, Nat.xor_lt_two_pow x0.isLt g.isLt⟩
    have hshiftX_inj : ∀ a b, shiftX a = shiftX b → a = b :=
      fun _ _ h => Fin.ext (xor_cancel_left (congrArg Fin.val h))
    have hsub : ((List.finRange (2 ^ n)).filter (stabsDir n A)).map shiftX ⊆ (List.finRange (2 ^ n)).filter A := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
      have hsg := (List.mem_filter.mp hg).2
      have hAx := beq_iff_eq.mp (List.all_eq_true.mp hsg x0 (List.mem_finRange x0))
      exact List.mem_filter.mpr ⟨List.mem_finRange _, by rw [hAx]; exact hx0⟩
    have hndS : (((List.finRange (2 ^ n)).filter (stabsDir n A)).map shiftX).Nodup :=
      nodup_map_inj_z4 hshiftX_inj _ (nodup_filter_z4 _ _ (List.nodup_finRange _))
    have hle : subsetCard (stabsDir n A) ≤ subsetCard A := by
      have := hndS.length_le_of_subset hsub
      simpa [subsetCard] using this
    refine ⟨by rw [hcardEq]; exact hle, ?_⟩
    intro heq
    have hstab_card : subsetCard (stabsDir n A) = subsetCard A := by rw [← hcardEq, heq]
    have hdisj : ∀ x : Fin (2 ^ n), ¬ (avoidsDir n A x = true ∧ stabsDir n A x = true) := by
      intro x ⟨hav, hst⟩
      have h1 := hcomp x hav x0
      have h2 := beq_iff_eq.mp (List.all_eq_true.mp hst x0 (List.mem_finRange x0))
      rw [h2, hx0] at h1; cases h1
    have hcover : ∀ x : Fin (2 ^ n), avoidsDir n A x = true ∨ stabsDir n A x = true := by
      intro x
      cases ha : avoidsDir n A x
      · cases hs : stabsDir n A x
        · exfalso
          have hle_sum : ∀ m : List (Fin (2 ^ n)),
              (∀ z ∈ m, ¬ (avoidsDir n A z = true ∧ stabsDir n A z = true)) →
              (m.filter (avoidsDir n A)).length + (m.filter (stabsDir n A)).length ≤ m.length := by
            intro m; induction m with
            | nil => intro _; simp
            | cons z zs ihz =>
              intro hnz; simp only [List.filter_cons, List.length_cons]
              have hz := hnz z List.mem_cons_self
              have hzs := ihz (fun q hq => hnz q (List.mem_cons_of_mem z hq))
              cases h1 : avoidsDir n A z <;> cases h2 : stabsDir n A z
              · simp; omega
              · simp; omega
              · simp; omega
              · exact absurd ⟨h1, h2⟩ hz
          have hlt_sum : ∀ l : List (Fin (2 ^ n)),
              (∀ w ∈ l, ¬ (avoidsDir n A w = true ∧ stabsDir n A w = true)) →
              (∃ w ∈ l, avoidsDir n A w = false ∧ stabsDir n A w = false) →
              (l.filter (avoidsDir n A)).length + (l.filter (stabsDir n A)).length < l.length := by
            intro l; induction l with
            | nil => intro _ ⟨_, hm, _⟩; cases hm
            | cons u us ihu =>
              intro hno ⟨w, hw, hw1, hw2⟩
              simp only [List.filter_cons, List.length_cons]
              cases List.mem_cons.mp hw with
              | inl hwu =>
                subst hwu
                have h1 := hle_sum us (fun z hz => hno z (List.mem_cons_of_mem w hz))
                simp [hw1, hw2]; omega
              | inr hmem =>
                have hlt := ihu (fun z hz => hno z (List.mem_cons_of_mem u hz)) ⟨w, hmem, hw1, hw2⟩
                have hu := hno u List.mem_cons_self
                cases h1 : avoidsDir n A u <;> cases h2 : stabsDir n A u
                · simp; omega
                · simp; omega
                · simp; omega
                · exact absurd ⟨h1, h2⟩ hu
          have hlt := hlt_sum (List.finRange (2 ^ n)) (fun w _ => hdisj w) ⟨x, List.mem_finRange x, ha, hs⟩
          rw [List.length_finRange] at hlt
          change subsetCard (avoidsDir n A) + subsetCard (stabsDir n A) < 2 ^ n at hlt
          omega
        · exact Or.inr rfl
      · exact Or.inl rfl
    have hact : ∀ x v : Fin (2 ^ n),
        A ⟨v.val ^^^ x.val, Nat.xor_lt_two_pow v.isLt x.isLt⟩ =
          xor (A v) (avoidsDir n A x) := by
      intro x v
      rcases hcover x with hav | hst
      · rw [hav, hcomp x hav v]; cases A v <;> rfl
      · have havF : avoidsDir n A x = false := by
          cases h : avoidsDir n A x
          · rfl
          · exact absurd ⟨h, hst⟩ (hdisj x)
        rw [havF, Bool.xor_false]
        exact beq_iff_eq.mp (List.all_eq_true.mp hst v (List.mem_finRange v))
    intro x y
    have hxy := hact ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ x0
    have hstep1 := hact y ⟨x0.val ^^^ x.val, Nat.xor_lt_two_pow x0.isLt x.isLt⟩
    have hstep2 := hact x x0
    have heq : (⟨x0.val ^^^ (x.val ^^^ y.val), Nat.xor_lt_two_pow x0.isLt (Nat.xor_lt_two_pow x.isLt y.isLt)⟩ : Fin (2 ^ n)) =
               ⟨(x0.val ^^^ x.val) ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow x0.isLt x.isLt) y.isLt⟩ :=
      Fin.ext (xor_assoc_nat x0.val x.val y.val).symm
    rw [heq, hstep1, hstep2] at hxy
    have hbit : ∀ a b c d : Bool, xor a d = xor (xor a b) c → d = xor b c := by decide
    exact hbit _ _ _ _ hxy.symm

/-! ## Section 5. Fiber Partition, Counting Equality & Master Strict Drop Theorem (`n ≥ 4`) -/

private def sumF {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumF f xs

private theorem sumF_le_sumF {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumF f l ≤ sumF g l := by
  intro l; induction l with
  | nil => intro _; simp [sumF]
  | cons a as ih =>
    intro h; simp only [sumF]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumF_eq_of_le_of_sum_eq {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumF f l = sumF g l → ∀ x ∈ l, f x = g x := by
  intro l; induction l with
  | nil => intro _ _ _ hm; cases hm
  | cons a as ih =>
    intro hle hsum x hx
    simp only [sumF] at hsum
    have ha := hle a List.mem_cons_self
    have hrest := sumF_le_sumF f g as (fun y hy => hle y (List.mem_cons_of_mem a hy))
    cases List.mem_cons.mp hx with
    | inl hxa => subst hxa; omega
    | inr hmem => exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) (by omega) x hmem

private theorem sumF_const {α : Type} (c : Nat) :
    ∀ l : List α, sumF (fun _ => c) l = l.length * c := by
  intro l; induction l with
  | nil => simp [sumF]
  | cons _ xs ih => simp [sumF, ih, Nat.succ_mul]; omega

/-- In `Z4Pow n`, if `S` is 4-AP-free and `c1 ≠ c2`, then `avoidsDir n (sliceAt n S c1) (c1 ⊕ c2) = true`
    OR `avoidsDir n (sliceAt n S c2) (c1 ⊕ c2) = true`. -/
theorem ap4Free_avoids_cross {n : Nat} {S : Fin (2 ^ n * 2 ^ n) → Bool}
    (hfree : (Z4Pow n).AP4Free S) {c1 c2 : Fin (2 ^ n)} (hne : c1 ≠ c2) :
    let d : Fin (2 ^ n) := ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
    avoidsDir n (sliceAt n S c1) d = true ∨ avoidsDir n (sliceAt n S c2) d = true := by
  intro d
  cases h1 : avoidsDir n (sliceAt n S c1) d
  · cases h2 : avoidsDir n (sliceAt n S c2) d
    · exfalso
      have hex : ∀ (A : Fin (2 ^ n) → Bool), avoidsDir n A d = false →
          ∃ v : Fin (2 ^ n), A v = true ∧ A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ = true := by
        intro A hf
        have hfind : ∀ l : List (Fin (2 ^ n)),
            (l.all fun v => !(A v && A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩)) = false →
            ∃ v ∈ l, A v = true ∧ A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ = true := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons u us ih =>
            intro h; simp only [List.all_cons, Bool.and_eq_false_iff] at h
            rcases h with hu | hus
            · cases ha1 : A u <;> cases ha2 : A ⟨u.val ^^^ d.val, Nat.xor_lt_two_pow u.isLt d.isLt⟩
              · simp [ha1, ha2] at hu
              · simp [ha1, ha2] at hu
              · simp [ha1, ha2] at hu
              · exact ⟨u, List.mem_cons_self, ha1, ha2⟩
            · obtain ⟨v, hv, h1', h2'⟩ := ih hus
              exact ⟨v, List.mem_cons_of_mem u hv, h1', h2'⟩
        obtain ⟨v, _, h1', h2'⟩ := hfind (List.finRange (2 ^ n)) hf
        exact ⟨v, h1', h2'⟩
      obtain ⟨v1, hv1a, hv1b⟩ := hex (sliceAt n S c1) h1
      obtain ⟨v2, hv2a, hv2b⟩ := hex (sliceAt n S c2) h2
      let t0 := z4Pack n c1.val v1.val c1.isLt v1.isLt
      let t1 := z4Pack n c2.val v2.val c2.isLt v2.isLt
      let g := (Z4Pow n).mul t1 ((Z4Pow n).inv t0)
      have hmul1 : (Z4Pow n).mul t0 g = t1 := by
        dsimp only [g]
        rw [z4Pow_comm n t1 ((Z4Pow n).inv t0), ← (Z4Pow n).mul_assoc, (Z4Pow n).mul_inv, (Z4Pow n).one_mul]
      have hgsq : (Z4Pow n).mul g g = z4Pack n 0 d.val (pow2_pos n) d.isLt := by
        rw [z4Pow_sq]
        apply z4Pack_ext rfl
        dsimp only [g, Z4Pow, t0, t1, d]
        simp only [z4C_pack]
        exact Nat.xor_comm c2.val c1.val
      have hmul2 : (Z4Pow n).mul ((Z4Pow n).mul t0 g) g =
          z4Pack n c1.val (v1.val ^^^ d.val) c1.isLt (Nat.xor_lt_two_pow v1.isLt d.isLt) := by
        rw [(Z4Pow n).mul_assoc, hgsq]
        dsimp only [t0]
        rw [z4Pow_mul_pack]
        apply z4Pack_ext
        · exact Nat.xor_zero _
        · rw [Nat.and_zero, Nat.xor_zero]
      have hmul3 : (Z4Pow n).mul ((Z4Pow n).mul ((Z4Pow n).mul t0 g) g) g =
          z4Pack n c2.val (v2.val ^^^ d.val) c2.isLt (Nat.xor_lt_two_pow v2.isLt d.isLt) := by
        rw [hmul1, (Z4Pow n).mul_assoc, hgsq]
        dsimp only [t1]
        rw [z4Pow_mul_pack]
        apply z4Pack_ext
        · exact Nat.xor_zero _
        · rw [Nat.and_zero, Nat.xor_zero]
      have hd_ne0 : d.val ≠ 0 := fun hz => hne (Fin.ext (xor_eq_zero_iff.mp hz))
      have hv_ne : ∀ v : Nat, v ≠ v ^^^ d.val := fun v heq => by
        have : d.val = 0 := by
          have := xor_cancel_left (c := v) (a := 0) (b := d.val) (by rw [Nat.xor_zero]; exact heq)
          exact this.symm
        exact hd_ne0 this
      have hc_ne : c1.val ≠ c2.val := fun h => hne (Fin.ext h)
      apply hfree
      refine ⟨t0, g, hv1a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmul1]; exact hv2a
      · rw [hmul2]; exact hv1b
      · rw [hmul3]; exact hv2b
      · rw [hmul1]; intro h; have hC := congrArg (z4C n) h; simp only [t0, t1, z4C_pack] at hC; exact hc_ne hC
      · rw [hmul2]; intro h; have hV := congrArg (z4V n) h; simp only [t0, z4V_pack] at hV; exact hv_ne v1.val hV
      · rw [hmul3]; intro h; have hC := congrArg (z4C n) h; simp only [t0, z4C_pack] at hC; exact hc_ne hC
      · rw [hmul2, hmul1]; intro h; have hC := congrArg (z4C n) h; simp only [t1, z4C_pack] at hC; exact hc_ne hC.symm
      · rw [hmul3, hmul1]; intro h; have hV := congrArg (z4V n) h; simp only [t1, z4V_pack] at hV; exact hv_ne v2.val hV
      · rw [hmul3, hmul2]; intro h; have hC := congrArg (z4C n) h; simp only [z4C_pack] at hC; exact hc_ne hC
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- Partition cardinality of `S` on `Z4Pow n` as the sum over all `2^n` fibers `c : Fin (2^n)`. -/
theorem subsetCard_eq_sum_slices (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) :
    subsetCard S = sumF (fun c => subsetCard (sliceAt n S c)) (List.finRange (2 ^ n)) := by
  let pairs : List (Fin (2 ^ n * 2 ^ n)) :=
    (List.finRange (2 ^ n)).flatMap fun c =>
      (List.finRange (2 ^ n)).map fun v => z4Pack n c.val v.val c.isLt v.isLt
  have hsum_flat : ∀ (cs : List (Fin (2 ^ n))),
      ((cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4Pack n c.val v.val c.isLt v.isLt).filter S).length =
      sumF (fun c => subsetCard (sliceAt n S c)) cs := by
    intro cs; induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
        List.length_map, sumF, ih, subsetCard]
      rfl
  rw [← hsum_flat (List.finRange (2 ^ n))]
  have hnd_pairs : pairs.Nodup := by
    dsimp only [pairs]
    have haux : ∀ cs : List (Fin (2 ^ n)), cs.Nodup →
        (cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4Pack n c.val v.val c.isLt v.isLt).Nodup := by
      intro cs; induction cs with
      | nil => intro _; exact List.nodup_nil
      | cons c rest ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj_z4 (fun v1 v2 h => Fin.ext (by have := congrArg (z4V n) h; simpa [z4V_pack] using this)) _ (List.nodup_finRange _),
          ih hnd.2, fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c2, hc2, hy2⟩ := List.mem_flatMap.mp hy
        obtain ⟨v2, _, heq⟩ := List.mem_map.mp hy2
        have hcEq : c = c2 := by
          apply Fin.ext
          have := congrArg (z4C n) heq
          simpa [z4C_pack] using this.symm
        exact hnd.1 (hcEq ▸ hc2)
    exact haux _ (List.nodup_finRange _)
  have hperm : pairs.Perm (List.finRange (2 ^ n * 2 ^ n)) :=
    (List.perm_ext_iff_of_nodup hnd_pairs (List.nodup_finRange _)).mpr fun x =>
      ⟨fun _ => List.mem_finRange x, fun _ => List.mem_flatMap.mpr
        ⟨⟨z4C n x, z4C_lt n x⟩, List.mem_finRange _, List.mem_map.mpr
          ⟨⟨z4V n x, z4V_lt n x⟩, List.mem_finRange _, z4Pack_eta n x⟩⟩⟩
  exact (hperm.filter S).length_eq.symm

/-- Size of the 2-torsion subgroup of `Z4Pow n` is `2^n`. -/
theorem torsion2Card_z4Pow (n : Nat) : torsion2Card (Z4Pow n) = 2 ^ n := by
  unfold torsion2Card fiber
  let zeros : List (Fin (2 ^ n * 2 ^ n)) :=
    (List.finRange (2 ^ n)).map fun v => z4Pack n 0 v.val (pow2_pos n) v.isLt
  have hnd : zeros.Nodup :=
    nodup_map_inj_z4 (fun v1 v2 h => Fin.ext (by have := congrArg (z4V n) h; simpa [z4V_pack] using this)) _ (List.nodup_finRange _)
  have hperm : ((List.finRange (2 ^ n * 2 ^ n)).filter (fun x => (Z4Pow n).mul x x == (Z4Pow n).one)).Perm zeros := by
    rw [List.perm_ext_iff_of_nodup (nodup_filter_z4 _ _ (List.nodup_finRange _)) hnd]
    intro x
    simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, List.mem_map, zeros]
    constructor
    · intro hsq
      rw [z4Pow_sq] at hsq
      have hc0 : z4C n x = 0 := by
        have := congrArg (z4V n) hsq
        simpa [Z4Pow, z4V_pack] using this
      refine ⟨⟨z4V n x, z4V_lt n x⟩, ?_⟩
      apply Fin.ext; dsimp [z4Pack]; rw [← hc0]
      exact congrArg Fin.val (z4Pack_eta n x)
    · rintro ⟨v, rfl⟩
      rw [z4Pow_sq]
      dsimp only [Z4Pow]
      apply z4Pack_ext rfl
      rw [z4C_pack]
  simpa [zeros] using hperm.length_eq

/-- Universal upper bound specialized to `Z4Pow n`: `subsetCard S ≤ 2 ^ (n - 1) * (2 ^ n + 1)`. -/
theorem z4Pow_upper {n : Nat} (hn : 1 ≤ n) :
    (Z4Pow n).UpperBound (2 ^ (n - 1) * (2 ^ n + 1)) := by
  intro S hfree
  have h := exponent4_abelian_upper (Z4Pow n) (z4Pow_comm n) (z4Pow_exp4 n) S hfree
  rw [torsion2Card_z4Pow] at h
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hcalc : 2 ^ n * 2 ^ n + 2 ^ n = 2 * (2 ^ (n - 1) * (2 ^ n + 1)) := by
    rw [hpow, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_assoc]
  omega

/-- Left-translation of `S` by `e` in `Z4Pow n` preserves `AP4Free` and `subsetCard`. -/
private theorem z4Pow_leftMul_pres {n : Nat} (e : Fin (2 ^ n * 2 ^ n))
    {S : Fin (2 ^ n * 2 ^ n) → Bool} (hfree : (Z4Pow n).AP4Free S) :
    (Z4Pow n).AP4Free (fun x => S ((Z4Pow n).mul e x)) ∧
    subsetCard (fun x => S ((Z4Pow n).mul e x)) = subsetCard S := by
  let G := Z4Pow n
  constructor
  · intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    have h1 : G.mul (G.mul e a) g = G.mul e (G.mul a g) := G.mul_assoc e a g
    have h2 : G.mul (G.mul (G.mul e a) g) g = G.mul e (G.mul (G.mul a g) g) := by
      rw [h1, G.mul_assoc]
    have h3 : G.mul (G.mul (G.mul (G.mul e a) g) g) g = G.mul e (G.mul (G.mul (G.mul a g) g) g) := by
      rw [h2, G.mul_assoc]
    apply hfree
    refine ⟨G.mul e a, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; exact m1
    · rw [h2]; exact m2
    · rw [h3]; exact m3
    · rw [h1]; intro h; exact d01 (G.mul_left_cancel h)
    · rw [h2]; intro h; exact d02 (G.mul_left_cancel h)
    · rw [h3]; intro h; exact d03 (G.mul_left_cancel h)
    · rw [h2, h1]; intro h; exact d12 (G.mul_left_cancel h)
    · rw [h3, h1]; intro h; exact d13 (G.mul_left_cancel h)
    · rw [h3, h2]; intro h; exact d23 (G.mul_left_cancel h)
  · have hnd : ((List.finRange (2 ^ n * 2 ^ n)).map (G.mul e)).Nodup :=
      nodup_map_inj_z4 (fun _ _ h => G.mul_left_cancel h) _ (List.nodup_finRange _)
    have hperm : ((List.finRange (2 ^ n * 2 ^ n)).map (G.mul e)).Perm (List.finRange (2 ^ n * 2 ^ n)) :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun y =>
        ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr
          ⟨G.mul (G.inv e) y, List.mem_finRange _, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩⟩
    have hlen := (hperm.filter S).length_eq
    rw [List.filter_map, List.length_map] at hlen
    exact hlen

/-- Helper 1: Equality `|S| = 2^(n-1)*(2^n + 1)` yields a translated 4-AP-free set `T` whose
    every nonzero fiber `c ≠ 0` has exact size `2^(n-1)` and avoids direction `c`. -/
private theorem z4Pow_eq_normalized {n : Nat} (hn : 1 ≤ n)
    {S : Fin (2 ^ n * 2 ^ n) → Bool} (hfree : (Z4Pow n).AP4Free S)
    (heq : subsetCard S = 2 ^ (n - 1) * (2 ^ n + 1)) :
    ∃ T : Fin (2 ^ n * 2 ^ n) → Bool,
      (Z4Pow n).AP4Free T ∧
      (∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true) ∧
      (∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) = 2 ^ (n - 1)) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hexHeavy : ∃ c0 : Fin (2 ^ n), 2 ^ (n - 1) < subsetCard (sliceAt n S c0) := by
    cases hf : (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) with
    | cons c0 _ =>
      have hc := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
      exact ⟨c0, of_decide_eq_true hc.2⟩
    | nil =>
      exfalso
      have hall : ∀ c ∈ List.finRange (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
        intro c hc
        by_cases hgt : 2 ^ (n - 1) < subsetCard (sliceAt n S c)
        · have hmem : c ∈ (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) :=
            List.mem_filter.mpr ⟨hc, decide_eq_true hgt⟩
          rw [hf] at hmem; cases hmem
        · omega
      have hsum := sumF_le_sumF (fun c => subsetCard (sliceAt n S c)) (fun _ => 2 ^ (n - 1)) _ hall
      rw [← subsetCard_eq_sum_slices, sumF_const, List.length_finRange, heq] at hsum
      have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (n - 1))] at hsum
      omega
  obtain ⟨c0, hc0_heavy⟩ := hexHeavy
  let e0 := z4Pack n c0.val 0 c0.isLt (pow2_pos n)
  let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
  have ⟨hTfree, hTcardEq⟩ := z4Pow_leftMul_pres e0 hfree
  have hTcard : subsetCard T = 2 ^ (n - 1) * (2 ^ n + 1) := by rw [hTcardEq, heq]
  have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos n⟩) := by
    have hsame : sliceAt n T ⟨0, pow2_pos n⟩ = sliceAt n S c0 := by
      funext v
      dsimp only [sliceAt, T, e0]
      rw [z4Pow_mul_pack]
      congr 1
      apply z4Pack_ext
      · exact Nat.xor_zero _
      · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
    rw [hsame]; exact hc0_heavy
  have hT0_no_avoid : ∀ d : Fin (2 ^ n), d.val ≠ 0 → avoidsDir n (sliceAt n T ⟨0, pow2_pos n⟩) d = false := by
    intro d _
    cases hav : avoidsDir n (sliceAt n T ⟨0, pow2_pos n⟩) d
    · rfl
    · exfalso
      have hb := card_le_half_of_avoids (sliceAt n T ⟨0, pow2_pos n⟩) d hav
      omega
  have hTc_avoids_c : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
    intro c hc0
    have hne0 : (⟨0, pow2_pos n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
    have hcross := ap4Free_avoids_cross hTfree hne0
    have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos n) c.isLt⟩ : Fin (2 ^ n)) = c := by
      apply Fin.ext; simp
    rw [hd_eq] at hcross
    rcases hcross with h0 | hc
    · rw [hT0_no_avoid c hc0] at h0; cases h0
    · exact hc
  have hTc_le_half : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
    intro c hc0
    have hb := card_le_half_of_avoids (sliceAt n T c) c (hTc_avoids_c c hc0)
    omega
  let cap : Fin (2 ^ n) → Nat := fun c => if c.val = 0 then 2 ^ n else 2 ^ (n - 1)
  have hcap_le : ∀ c ∈ List.finRange (2 ^ n), subsetCard (sliceAt n T c) ≤ cap c := by
    intro c _; dsimp only [cap]; split
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · rename_i hne0; exact hTc_le_half c hne0
  have hcap_sum : sumF cap (List.finRange (2 ^ n)) = 2 ^ (n - 1) * (2 ^ n + 1) := by
    have hsplit : ∀ l : List (Fin (2 ^ n)), l.Nodup →
        sumF cap l = l.length * 2 ^ (n - 1) +
          (if (⟨0, pow2_pos n⟩ : Fin (2 ^ n)) ∈ l then 2 ^ (n - 1) else 0) := by
      intro l; induction l with
      | nil => intro _; simp [sumF]
      | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        have hrec := ih hnd.2
        simp only [sumF, List.length_cons, Nat.succ_mul]
        rw [hrec]
        by_cases ha0 : a.val = 0
        · have haeq : a = ⟨0, pow2_pos n⟩ := Fin.ext ha0
          subst haeq
          have hnot : ¬ (⟨0, pow2_pos n⟩ : Fin (2 ^ n)) ∈ as := hnd.1
          have hmem : (⟨0, pow2_pos n⟩ : Fin (2 ^ n)) ∈ ⟨0, pow2_pos n⟩ :: as := List.mem_cons_self
          simp only [cap, ↓reduceIte, hnot, hmem]
          omega
        · have hne0 : a ≠ ⟨0, pow2_pos n⟩ := fun h => ha0 (congrArg Fin.val h)
          have hiff : ((⟨0, pow2_pos n⟩ : Fin (2 ^ n)) ∈ a :: as) ↔ ((⟨0, pow2_pos n⟩ : Fin (2 ^ n)) ∈ as) := by
            simp [List.mem_cons, hne0.symm]
          simp only [cap, ha0, ↓reduceIte, hiff]
          omega
    have hs := hsplit (List.finRange (2 ^ n)) (List.nodup_finRange _)
    simp only [List.length_finRange, List.mem_finRange, ↓reduceIte] at hs
    rw [hs, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (n - 1))]
  have hT_sum_eq : sumF (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) =
      sumF cap (List.finRange (2 ^ n)) := by
    rw [← subsetCard_eq_sum_slices, hTcard, hcap_sum]
  refine ⟨T, hTfree, hTc_avoids_c, fun c hc0 => ?_⟩
  have heqC := sumF_eq_of_le_of_sum_eq _ cap _ hcap_le hT_sum_eq c (List.mem_finRange c)
  dsimp only [cap] at heqC
  simp only [hc0, ↓reduceIte] at heqC
  exact heqC

/-- Helper 2: Double-counting directed avoided pairs over nonzero fibers forces EVERY
    nonzero fiber to have maximum avoided-set size `2^(n-1)` and EVERY distinct pair to
    be covered by exactly one side (zero slack!). -/
private theorem z4Pow_zero_slack_counting {n : Nat} (hn : 1 ≤ n)
    {T : Fin (2 ^ n * 2 ^ n) → Bool} (hTfree : (Z4Pow n).AP4Free T)
    (hTc_avoids_c : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true)
    (hTc_exact : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) = 2 ^ (n - 1)) :
    (∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (avoidsDir n (sliceAt n T c)) = 2 ^ (n - 1)) ∧
    (∀ c1 c2 : Fin (2 ^ n), c1.val ≠ 0 → c2.val ≠ 0 → c1 ≠ c2 →
      let d : Fin (2 ^ n) := ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
      xor (avoidsDir n (sliceAt n T c1) d) (avoidsDir n (sliceAt n T c2) d) = true) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  let nz : List (Fin (2 ^ n)) := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
  have hnz_mem : ∀ c : Fin (2 ^ n), c ∈ nz ↔ c.val ≠ 0 := fun c => by simp [nz]
  have hnz_nd : nz.Nodup := nodup_filter_z4 _ _ (List.nodup_finRange _)
  have hnz_len : nz.length = 2 ^ n - 1 := by
    have haux : ∀ l : List (Fin (2 ^ n)),
        (l.filter (fun c => decide (c.val ≠ 0))).length +
        (l.filter (fun c => decide (c.val = 0))).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons u us ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hu : u.val = 0
        · simp [hu] at ih ⊢; omega
        · simp [hu] at ih ⊢; omega
    have hsum := haux (List.finRange (2 ^ n))
    rw [List.length_finRange] at hsum
    have hzero1 : ((List.finRange (2 ^ n)).filter (fun c => decide (c.val = 0))).length = 1 := by
      have hp : ((List.finRange (2 ^ n)).filter (fun c => decide (c.val = 0))).Perm [⟨0, pow2_pos n⟩] :=
        (List.perm_ext_iff_of_nodup (nodup_filter_z4 _ _ (List.nodup_finRange _)) (by simp)).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      exact hp.length_eq
    change nz.length + _ = 2 ^ n at hsum
    omega
  let deg : Fin (2 ^ n) → Nat := fun c =>
    (nz.filter fun c' => decide (c' ≠ c) &&
      avoidsDir n (sliceAt n T c) ⟨c.val ^^^ c'.val, Nat.xor_lt_two_pow c.isLt c'.isLt⟩).length
  have hdeg_eq : ∀ c ∈ nz, deg c + 1 = subsetCard (avoidsDir n (sliceAt n T c)) := by
    intro c hc
    have hc0 : c.val ≠ 0 := (hnz_mem c).mp hc
    have hcardC : 2 * subsetCard (sliceAt n T c) = 2 ^ n := by rw [hTc_exact c hc0]; omega
    have havC : avoidsDir n (sliceAt n T c) c = true := hTc_avoids_c c hc0
    have hav0 : avoidsDir n (sliceAt n T c) ⟨0, pow2_pos n⟩ = false := by
      cases h0 : avoidsDir n (sliceAt n T c) ⟨0, pow2_pos n⟩
      · rfl
      · exfalso
        have h1 := avoidsDir_complement (sliceAt n T c) hcardC ⟨0, pow2_pos n⟩ h0 ⟨0, pow2_pos n⟩
        have hz : (⟨0 ^^^ 0, Nat.xor_lt_two_pow (pow2_pos n) (pow2_pos n)⟩ : Fin (2 ^ n)) = ⟨0, pow2_pos n⟩ := rfl
        rw [hz] at h1
        cases hb : sliceAt n T c ⟨0, pow2_pos n⟩ <;> rw [hb] at h1 <;> cases h1
    let shiftC : Fin (2 ^ n) → Fin (2 ^ n) := fun c' => ⟨c.val ^^^ c'.val, Nat.xor_lt_two_pow c.isLt c'.isLt⟩
    have hshiftC_inv : ∀ x, shiftC (shiftC x) = x :=
      fun x => Fin.ext (xor_cancel_invol_left x.val c.val)
    have hshiftC_inj : ∀ x y, shiftC x = shiftC y → x = y := fun x y h => by
      have := congrArg shiftC h; rw [hshiftC_inv, hshiftC_inv] at this; exact this
    let L1 := (nz.filter fun c' => decide (c' ≠ c) && avoidsDir n (sliceAt n T c) (shiftC c')).map shiftC
    let L2 := ((List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c))).filter (fun d => decide (d ≠ c))
    have hpermL : L1.Perm L2 := by
      rw [List.perm_ext_iff_of_nodup (nodup_map_inj_z4 hshiftC_inj _ (nodup_filter_z4 _ _ hnz_nd))
          (nodup_filter_z4 _ _ (nodup_filter_z4 _ _ (List.nodup_finRange _)))]
      intro d
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, hnz_mem]
      constructor
      · rintro ⟨c', ⟨hc'0, _, hav⟩, rfl⟩
        refine ⟨hav, fun hEq => hc'0 ?_⟩
        have hv : c.val ^^^ c'.val = c.val := congrArg Fin.val hEq
        exact (xor_cancel_left (c := c.val) (a := c'.val) (b := 0) (by rw [Nat.xor_zero]; exact hv))
      · rintro ⟨hav, hdne⟩
        refine ⟨shiftC d, ⟨?_, ?_, ?_⟩, hshiftC_inv d⟩
        · intro hz; exact hdne (Fin.ext (xor_eq_zero_iff.mp hz).symm)
        · intro hEq
          have hd0 : d = ⟨0, pow2_pos n⟩ := by
            have := congrArg shiftC hEq; rw [hshiftC_inv] at this
            rw [this]; exact Fin.ext (xor_self_cancel c.val)
          rw [hd0, hav0] at hav; cases hav
        · rw [hshiftC_inv]; exact hav
    have hlenL : deg c = L2.length := by simpa [deg, L1, shiftC] using hpermL.length_eq
    have hc_in : c ∈ (List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c)) :=
      List.mem_filter.mpr ⟨List.mem_finRange c, havC⟩
    have hrem1 : ∀ l : List (Fin (2 ^ n)), l.Nodup → c ∈ l →
        (l.filter (fun d => decide (d ≠ c))).length + 1 = l.length := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons u us ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        simp only [List.filter_cons, List.length_cons]
        cases List.mem_cons.mp hm with
        | inl hcu =>
          subst hcu
          have hkeep : us.filter (fun d => decide (d ≠ c)) = us := by
            rw [List.filter_eq_self]
            intro d hd; simp only [decide_eq_true_eq]
            exact fun hEq => hnd.1 (hEq ▸ hd)
          rw [ite_eq_right (fun h => absurd h (by simp)), hkeep]
        | inr hmem =>
          have hne : u ≠ c := fun h => hnd.1 (h ▸ hmem)
          have hrec := ih hnd.2 hmem
          simp [hne]; omega
    have hL2 := hrem1 _ (nodup_filter_z4 _ _ (List.nodup_finRange _)) hc_in
    rw [← hlenL] at hL2; exact hL2
  have hdeg_le : ∀ c ∈ nz, deg c ≤ 2 ^ (n - 1) - 1 := by
    intro c hc
    have hc0 : c.val ≠ 0 := (hnz_mem c).mp hc
    have hcardC : 2 * subsetCard (sliceAt n T c) = 2 ^ n := by rw [hTc_exact c hc0]; omega
    have h1 := (avoids_card_le_and_hom hn (sliceAt n T c) hcardC c (hTc_avoids_c c hc0)).1
    have h2 := hdeg_eq c hc
    rw [hTc_exact c hc0] at h1; omega
  let ind : Fin (2 ^ n) → Fin (2 ^ n) → Nat := fun c1 c2 =>
    if decide (c1 ≠ c2) && avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
    then 1 else 0
  have hdeg_sum_ind : ∀ c1 : Fin (2 ^ n), deg c1 = sumF (fun c2 => ind c1 c2) nz := by
    intro c1
    have haux : ∀ l : List (Fin (2 ^ n)),
        (l.filter fun c2 => decide (c2 ≠ c1) &&
          avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩).length =
        sumF (fun c2 => ind c1 c2) l := by
      intro l; induction l with
      | nil => rfl
      | cons u us ih =>
        simp only [List.filter_cons, sumF]
        dsimp only [ind] at ih ⊢
        have hne_sym : decide (u ≠ c1) = decide (c1 ≠ u) := by
          by_cases h : c1 = u <;> simp [h, Ne.symm]
        rw [hne_sym]
        cases (decide (c1 ≠ u) && avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ u.val, Nat.xor_lt_two_pow c1.isLt u.isLt⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
        · simp only [↓reduceIte, List.length_cons, ih]; omega
    exact haux nz
  have hind_ge1 : ∀ c1 ∈ nz, ∀ c2 ∈ nz, c1 ≠ c2 → 1 ≤ ind c1 c2 + ind c2 c1 := by
    intro c1 _ c2 _ hne12
    have hcr := ap4Free_avoids_cross hTfree hne12
    have hxor_comm : (⟨c2.val ^^^ c1.val, Nat.xor_lt_two_pow c2.isLt c1.isLt⟩ : Fin (2 ^ n)) =
                     ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩ :=
      Fin.ext (Nat.xor_comm c2.val c1.val)
    dsimp only [ind]; rw [hxor_comm]
    have hne21 : c2 ≠ c1 := hne12.symm
    rcases hcr with h1 | h2
    · simp [hne12, h1]
    · simp [hne21, h2]
  have hsum_add : ∀ (ls : List (Fin (2 ^ n))) (f g : Fin (2 ^ n) → Nat),
      sumF (fun y => f y + g y) ls = sumF f ls + sumF g ls := by
    intro ls f g; induction ls with
    | nil => simp [sumF]
    | cons u us ihu => simp [sumF, ihu]; omega
  have hsum_swap : ∀ (l1 l2 : List (Fin (2 ^ n))) (F : Fin (2 ^ n) → Fin (2 ^ n) → Nat),
      sumF (fun x => sumF (fun y => F x y) l2) l1 = sumF (fun y => sumF (fun x => F x y) l1) l2 := by
    intro l1; induction l1 with
    | nil =>
      intro l2 F
      have hz : ∀ ls : List (Fin (2 ^ n)), sumF (fun _ => 0) ls = 0 := by
        intro ls; induction ls with | nil => rfl | cons _ xs ih => simp [sumF, ih]
      simpa [sumF] using (hz l2).symm
    | cons a as ih =>
      intro l2 F
      simp only [sumF, ih l2 F]
      exact (hsum_add l2 (fun y => F a y) (fun y => sumF (fun x => F x y) as)).symm
  let low : Fin (2 ^ n) → Fin (2 ^ n) → Nat := fun c1 c2 => if c1 = c2 then 0 else 1
  have hpair_ge : ∀ c1 ∈ nz, ∀ c2 ∈ nz, low c1 c2 ≤ ind c1 c2 + ind c2 c1 := by
    intro c1 hc1 c2 hc2; dsimp only [low]; split
    · exact Nat.zero_le _
    · rename_i hne12; exact hind_ge1 c1 hc1 c2 hc2 hne12
  have hlow_row : ∀ c1 ∈ nz, sumF (fun c2 => low c1 c2) nz = nz.length - 1 := by
    intro c1 hc1
    have haux : ∀ l : List (Fin (2 ^ n)), l.Nodup → c1 ∈ l →
        sumF (fun c2 => if c1 = c2 then 0 else 1) l + 1 = l.length := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons u us ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        simp only [sumF, List.length_cons]
        cases List.mem_cons.mp hm with
        | inl heq =>
          subst heq
          have hall1 : ∀ w ∈ us, (if c1 = w then 0 else 1) = 1 :=
            fun w hw => by simp [show c1 ≠ w from fun h => hnd.1 (h ▸ hw)]
          have h1 : sumF (fun c2 => if c1 = c2 then 0 else 1) us = us.length := by
            have hle1 := sumF_le_sumF (fun c2 => if c1 = c2 then 0 else 1) (fun _ => 1) us
              (fun w hw => by rw [hall1 w hw]; exact Nat.le_refl 1)
            have hge1 := sumF_le_sumF (fun _ => 1) (fun c2 => if c1 = c2 then 0 else 1) us
              (fun w hw => by rw [hall1 w hw]; exact Nat.le_refl 1)
            rw [sumF_const, Nat.mul_one] at hle1 hge1; omega
          simp [h1]
        | inr hmem =>
          have hne : c1 ≠ u := fun h => hnd.1 (h ▸ hmem)
          have hrec := ih hnd.2 hmem
          simp [hne]; omega
    have h := haux nz hnz_nd hc1
    dsimp only [low]; omega
  have hlow_tot : sumF (fun c1 => sumF (fun c2 => low c1 c2) nz) nz = (2 ^ n - 1) * (2 ^ n - 2) := by
    have h1 : sumF (fun c1 => sumF (fun c2 => low c1 c2) nz) nz = sumF (fun _ => nz.length - 1) nz := by
      have ha := sumF_le_sumF (fun c1 => sumF (fun c2 => low c1 c2) nz) (fun _ => nz.length - 1) nz
        (fun c1 hc1 => by rw [hlow_row c1 hc1]; exact Nat.le_refl _)
      have hb := sumF_le_sumF (fun _ => nz.length - 1) (fun c1 => sumF (fun c2 => low c1 c2) nz) nz
        (fun c1 hc1 => by rw [hlow_row c1 hc1]; exact Nat.le_refl _)
      omega
    rw [h1, sumF_const, hnz_len, show 2 ^ n - 1 - 1 = 2 ^ n - 2 by omega]
  have hdouble_eq : sumF (fun c1 => sumF (fun c2 => ind c1 c2 + ind c2 c1) nz) nz = 2 * sumF deg nz := by
    have hcongr : ∀ l : List (Fin (2 ^ n)),
        sumF (fun c1 => sumF (fun c2 => ind c1 c2 + ind c2 c1) nz) l =
        sumF (fun c1 => sumF (fun c2 => ind c1 c2) nz) l +
        sumF (fun c1 => sumF (fun c2 => ind c2 c1) nz) l := by
      intro l; induction l with
      | nil => simp [sumF]
      | cons u us ih =>
        change sumF (fun c2 => ind u c2 + ind c2 u) nz +
            sumF (fun c1 => sumF (fun c2 => ind c1 c2 + ind c2 c1) nz) us =
          (sumF (fun c2 => ind u c2) nz + sumF (fun c1 => sumF (fun c2 => ind c1 c2) nz) us) +
          (sumF (fun c2 => ind c2 u) nz + sumF (fun c1 => sumF (fun c2 => ind c2 c1) nz) us)
        rw [hsum_add nz (fun c2 => ind u c2) (fun c2 => ind c2 u), ih]; omega
    have hdeg_congr : ∀ l : List (Fin (2 ^ n)),
        sumF (fun c1 => sumF (fun c2 => ind c1 c2) nz) l = sumF deg l := by
      intro l; induction l with
      | nil => rfl
      | cons u us ih => simp [sumF, ih, hdeg_sum_ind u]
    rw [hcongr nz, hsum_swap nz nz (fun c1 c2 => ind c2 c1), hdeg_congr nz]; omega
  have htot_ge : (2 ^ n - 1) * (2 ^ n - 2) ≤ 2 * sumF deg nz := by
    have h1 := sumF_le_sumF _ _ nz fun c1 hc1 => sumF_le_sumF _ _ nz fun c2 hc2 => hpair_ge c1 hc1 c2 hc2
    rw [hlow_tot, hdouble_eq] at h1; exact h1
  have hprod : 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1)) = (2 ^ n - 1) * (2 ^ n - 2) := by
    have h2e : 2 * (2 ^ (n - 1) - 1) = 2 ^ n - 2 := by
      have : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by decide)
      omega
    calc 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1))
        = (2 ^ n - 1) * (2 * (2 ^ (n - 1) - 1)) := by ac_rfl
      _ = (2 ^ n - 1) * (2 ^ n - 2) := by rw [h2e]
  have hsum_deg_le : sumF deg nz ≤ (2 ^ n - 1) * (2 ^ (n - 1) - 1) := by
    have h1 := sumF_le_sumF deg (fun _ => 2 ^ (n - 1) - 1) nz hdeg_le
    rw [sumF_const, hnz_len] at h1; exact h1
  have hsum_deg_eq : sumF deg nz = sumF (fun _ => 2 ^ (n - 1) - 1) nz := by
    rw [sumF_const, hnz_len]; omega
  have hdeg_all_max := sumF_eq_of_le_of_sum_eq deg (fun _ => 2 ^ (n - 1) - 1) nz hdeg_le hsum_deg_eq
  constructor
  · intro c hc0
    have hc : c ∈ nz := (hnz_mem c).mpr hc0
    have h1 := hdeg_eq c hc
    have h2 := hdeg_all_max c hc
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by decide)
    omega
  · intro c1 c2 hc10 hc20 hne12
    have hc1 : c1 ∈ nz := (hnz_mem c1).mpr hc10
    have hc2 : c2 ∈ nz := (hnz_mem c2).mpr hc20
    have hsum_eq : sumF (fun c1 => sumF (fun c2 => low c1 c2) nz) nz =
        sumF (fun c1 => sumF (fun c2 => ind c1 c2 + ind c2 c1) nz) nz := by
      rw [hlow_tot, hdouble_eq]; omega
    have hrowEq := sumF_eq_of_le_of_sum_eq
      (fun c1 => sumF (fun c2 => low c1 c2) nz)
      (fun c1 => sumF (fun c2 => ind c1 c2 + ind c2 c1) nz) nz
      (fun u hu => sumF_le_sumF _ _ nz fun v hv => hpair_ge u hu v hv)
      hsum_eq c1 hc1
    have hcellEq := sumF_eq_of_le_of_sum_eq
      (fun c2 => low c1 c2) (fun c2 => ind c1 c2 + ind c2 c1) nz
      (fun v hv => hpair_ge c1 hc1 v hv) hrowEq c2 hc2
    have h1 : ind c1 c2 + ind c2 c1 = 1 := by simpa [low, hne12] using hcellEq.symm
    have hxor_comm : (⟨c2.val ^^^ c1.val, Nat.xor_lt_two_pow c2.isLt c1.isLt⟩ : Fin (2 ^ n)) =
                     ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩ :=
      Fin.ext (Nat.xor_comm c2.val c1.val)
    dsimp only [ind] at h1
    rw [hxor_comm] at h1
    have hne21 : c2 ≠ c1 := hne12.symm
    cases hb1 : avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩ <;>
      cases hb2 : avoidsDir n (sliceAt n T c2) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩ <;>
      simp [hne12, hne21, hb1, hb2] at h1 ⊢

/-- **MAIN INFINITE-DIMENSIONAL STRICT DROP THEOREM (`z4Pow_strict_drop_ge_4`)**:
    For EVERY `n ≥ 4` and EVERY 4-AP-free subset `S ⊆ Z_4^n`,
    `subsetCard S < 2 ^ (n - 1) * (2 ^ n + 1)` strictly!
    (Zero search, zero Mathlib, standard axioms only.) -/
theorem z4Pow_strict_drop_ge_4 {n : Nat} (hn : 4 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    subsetCard S < 2 ^ (n - 1) * (2 ^ n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hle := z4Pow_upper hn1 S hfree
  by_cases heq : subsetCard S = 2 ^ (n - 1) * (2 ^ n + 1)
  · exfalso
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨T, hTfree, hTc_avoids_c, hTc_exact⟩ := z4Pow_eq_normalized hn1 hfree heq
    obtain ⟨hav_max, hpair_xor⟩ := z4Pow_zero_slack_counting hn1 hTfree hTc_avoids_c hTc_exact
    let χ : Nat → Nat → Bool := fun c x =>
      if hc : c < 2 ^ n then
        if hx : x < 2 ^ n then avoidsDir n (sliceAt n T ⟨c, hc⟩) ⟨x, hx⟩ else false
      else false
    let a : Nat → Nat := fun c => bitMask (fun i => χ c (1 <<< i)) n
    have ha_dot : ∀ c, 1 ≤ c → c < 2 ^ n → ∀ x, x < 2 ^ n →
        χ c x = parityDot n (a c) x := by
      intro c hc1 hcn x hxn
      have hc0 : (⟨c, hcn⟩ : Fin (2 ^ n)).val ≠ 0 := by dsimp; omega
      have hcardC : 2 * subsetCard (sliceAt n T ⟨c, hcn⟩) = 2 ^ n := by
        rw [hTc_exact ⟨c, hcn⟩ hc0]; omega
      have havC := hTc_avoids_c ⟨c, hcn⟩ hc0
      have havCard : subsetCard (avoidsDir n (sliceAt n T ⟨c, hcn⟩)) = subsetCard (sliceAt n T ⟨c, hcn⟩) := by
        rw [hav_max ⟨c, hcn⟩ hc0, hTc_exact ⟨c, hcn⟩ hc0]
      have hhom := (avoids_card_le_and_hom hn1 (sliceAt n T ⟨c, hcn⟩) hcardC ⟨c, hcn⟩ havC).2 havCard
      have h0 : χ c 0 = false := by
        have hself := hhom ⟨0, pow2_pos n⟩ ⟨0, pow2_pos n⟩
        simp only [Nat.xor_zero] at hself
        have hz : avoidsDir n (sliceAt n T ⟨c, hcn⟩) ⟨0, pow2_pos n⟩ = false := by
          cases h : avoidsDir n (sliceAt n T ⟨c, hcn⟩) ⟨0, pow2_pos n⟩ <;> simp_all
        simp [χ, hcn, pow2_pos n, hz]
      have hxor : ∀ u v, u < 2 ^ n → v < 2 ^ n → χ c (u ^^^ v) = xor (χ c u) (χ c v) := by
        intro u v hu hv
        have huv : u ^^^ v < 2 ^ n := Nat.xor_lt_two_pow hu hv
        simp only [χ, hcn, hu, hv, huv, ↓reduceDIte]
        exact hhom ⟨u, hu⟩ ⟨v, hv⟩
      exact hom_eq_parityDot n (χ c) h0 hxor x hxn
    apply no_skew_tournament_ge_4 hn a
    · intro c _ _; exact bitMask_lt _ n
    · intro c1 c2 hc11 hc1n hc21 hc2n hne12
      let f1 : Fin (2 ^ n) := ⟨c1, hc1n⟩
      let f2 : Fin (2 ^ n) := ⟨c2, hc2n⟩
      have hf10 : f1.val ≠ 0 := by dsimp [f1]; omega
      have hf20 : f2.val ≠ 0 := by dsimp [f2]; omega
      have hfne : f1 ≠ f2 := fun h => hne12 (congrArg Fin.val h)
      have hsum1 := hpair_xor f1 f2 hf10 hf20 hfne
      dsimp only at hsum1
      have hd1 : avoidsDir n (sliceAt n T f1) ⟨c1 ^^^ c2, Nat.xor_lt_two_pow hc1n hc2n⟩ =
          xor (parityDot n (a c1) c1) (parityDot n (a c1) c2) := by
        have h := ha_dot c1 hc11 hc1n (c1 ^^^ c2) (Nat.xor_lt_two_pow hc1n hc2n)
        rw [parityDot_xor_right] at h
        simpa [χ, hc1n, Nat.xor_lt_two_pow hc1n hc2n] using h
      have hd2 : avoidsDir n (sliceAt n T f2) ⟨c1 ^^^ c2, Nat.xor_lt_two_pow hc1n hc2n⟩ =
          xor (parityDot n (a c2) c1) (parityDot n (a c2) c2) := by
        have h := ha_dot c2 hc21 hc2n (c1 ^^^ c2) (Nat.xor_lt_two_pow hc1n hc2n)
        rw [parityDot_xor_right] at h
        simpa [χ, hc2n, Nat.xor_lt_two_pow hc1n hc2n] using h
      have hdiag1 : parityDot n (a c1) c1 = true := by
        have h := ha_dot c1 hc11 hc1n c1 hc1n
        have hav := hTc_avoids_c f1 hf10
        simp only [χ, hc1n, ↓reduceDIte] at h
        exact h.symm.trans hav
      have hdiag2 : parityDot n (a c2) c2 = true := by
        have h := ha_dot c2 hc21 hc2n c2 hc2n
        have hav := hTc_avoids_c f2 hf20
        simp only [χ, hc2n, ↓reduceDIte] at h
        exact h.symm.trans hav
      rw [hd1, hd2, hdiag1, hdiag2] at hsum1
      cases h1 : parityDot n (a c1) c2 <;> cases h2 : parityDot n (a c2) c1 <;>
        simp [h1, h2] at hsum1 ⊢
  · omega

/-- **Concrete Order-256 Corollary**: `α_4(Z_4^4) ≤ 135 < 136` (strictly below `(256 + 16)/2 = 136`)! -/
theorem upper_Z4Pow4_135 : (Z4Pow 4).UpperBound 135 := by
  intro S hfree
  have h := z4Pow_strict_drop_ge_4 (n := 4) (by decide) S hfree
  change subsetCard S < 136 at h
  omega

/-- **Complete Sharp Dichotomy Statement (`z4Pow_sharp_dichotomy`)**:
    1. Universal upper bound for all `n ≥ 1`: `α_4(Z_4^n) ≤ 2^(n-1) * (2^n + 1)`.
    2. Exact attainment at `n = 1, 2, 3`: `Z_4 = 3`, `Z_4^2 = 10`, `Z_4^3 = 36`.
    3. Strict failure for EVERY `n ≥ 4`: `α_4(Z_4^n) ≤ 2^(n-1) * (2^n + 1) - 1`. -/
theorem z4Pow_sharp_dichotomy :
    (∀ n : Nat, 1 ≤ n → (Z4Pow n).UpperBound (2 ^ (n - 1) * (2 ^ n + 1))) ∧
    (Z4.ExactMax 3 ∧ Z4xZ4.ExactMax 10 ∧ Z4xZ4xZ4.ExactMax 36) ∧
    (∀ n : Nat, 4 ≤ n → (Z4Pow n).UpperBound (2 ^ (n - 1) * (2 ^ n + 1) - 1)) := by
  refine ⟨fun n hn => z4Pow_upper hn, ⟨exact_Z4, exact_Z4xZ4, exact_Z4xZ4xZ4⟩, ?_⟩
  intro n hn S hfree
  have h := z4Pow_strict_drop_ge_4 hn S hfree
  omega

end Z4RankObstruction
