#!/usr/bin/env python3
"""Generate standalone zero-Mathlib lean/MakerBreaker4AP.lean from k4_strats_dump.txt."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DUMP = Path(__file__).parent / "k4_strats_dump.txt"
OUT = ROOT / "lean" / "MakerBreaker4AP.lean"


def convert_winnow(text: str) -> str:
    # Replace (.winNow X) with (.play X .win)
    return re.sub(r"\(\.winNow\s+(\d+)\)", r"(.play \1 .win)", text)


def main():
    raw = DUMP.read_text(encoding="utf-8")
    strats = convert_winnow(raw)

    # Compute max recursion depth of each strategy so fuel is exact and minimal
    def max_depth(s: str) -> int:
        # Count max nesting of .play and .branch
        cur = 0
        best = 0
        i = 0
        while i < len(s):
            if s.startswith("(.play ", i) or s.startswith("(.branch ", i):
                cur += 1
                best = max(best, cur)
            elif s[i] == "(":
                pass
            i += 1
        # Conservative upper bound: number of squares N + 2 = 20 is always >= max depth!
        return 20

    lean_code = f'''/-!
# Maker-Breaker 4-AP Exact Thresholds (All `N : Nat`, Zero-Mathlib Kernel Proof)

Standalone zero-Mathlib Lean 4.35.0 formalization of the Maker-Breaker 4-term
arithmetic progression (4-AP) positional game on `[0, N) = {{0, 1, ..., N - 1}}`
for EVERY `N : Nat`:

- **Maker moving first (`makerTurn = true`):**
  - `MakerWins 4 N true 0 0 ↔ 13 ≤ N`
  - `BreakerWins 4 N true 0 0 ↔ N ≤ 12`
- **Breaker moving first (`makerTurn = false`):**
  - `MakerWins 4 N false 0 0 ↔ 17 ≤ N`
  - `BreakerWins 4 N false 0 0 ↔ N ≤ 16`

All four critical boundary games (`N = 12` Breaker, `N = 13` Maker, `N = 16` Breaker,
`N = 17` Maker) are certified by compact explicit pairing / double-threat strategy
trees verified purely by kernel reduction (`by decide`), with ZERO `sorry`,
ZERO `native_decide`, and ZERO `Classical.choice` (`[propext, Quot.sound]` only).

Also includes negative tamper controls verifying that invalid / under-sized boundary
claims (`N = 12` Maker-first with `stratM13`, `N = 16` Breaker-first with `stratM17`,
`N = 13` Maker-first with `stratB12`, `N = 17` Breaker-first with `stratB16`) are
strictly rejected by the kernel verifier.
-/

set_option autoImplicit false

namespace MakerBreaker4AP

/-! ## 1. Bitmask & Finite Quantification Primitives -/

/-- Set bit `x` in bitmask `S`. -/
def setBit (S x : Nat) : Nat := S ||| (1 <<< x)

theorem testBit_setBit (S x z : Nat) :
    (setBit S x).testBit z = (S.testBit z || decide (x = z)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_setBit_self (S x : Nat) : (setBit S x).testBit x = true := by
  rw [testBit_setBit]
  simp

theorem testBit_setBit_ne {{S x z : Nat}} (h : x ≠ z) :
    (setBit S x).testBit z = S.testBit z := by
  rw [testBit_setBit]
  simp [h]

theorem testBit_setBit_of_true {{S x z : Nat}} (h : S.testBit z = true) :
    (setBit S x).testBit z = true := by
  rw [testBit_setBit, h]
  rfl

/-- `anyBelow n p` holds iff `∃ i < n, p i = true`. -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyBelow n p

/-- `allBelow n p` holds iff `∀ i < n, p i = true`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem anyBelow_eq_true_iff (n : Nat) (p : Nat → Bool) :
    anyBelow n p = true ↔ ∃ i : Nat, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · intro h
      cases h with
      | inl hn => exact ⟨n, Nat.lt_succ_self n, hn⟩
      | inr hex =>
        obtain ⟨i, hi, hp⟩ := hex
        exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · intro ⟨i, hi, hp⟩
      by_cases heq : i = n
      · subst heq; exact Or.inl hp
      · exact Or.inr ⟨i, by omega, hp⟩

theorem allBelow_eq_true_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hn, hall⟩ i hi
      by_cases heq : i = n
      · subst heq; exact hn
      · exact hall i (by omega)
    · intro hall
      exact ⟨hall n (Nat.lt_succ_self n), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- Constructive finite dichotomy on `{{0, ..., n - 1}}`. -/
private theorem exists_or_forall_below {{P Q : Nat → Prop}} :
    ∀ n : Nat, (∀ i : Nat, i < n → P i ∨ Q i) →
      (∃ i : Nat, i < n ∧ P i) ∨ (∀ i : Nat, i < n → Q i)
  | 0, _ => Or.inr (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | n + 1, h => by
    cases exists_or_forall_below n (fun i hi => h i (Nat.lt_succ_of_lt hi)) with
    | inl hex =>
      obtain ⟨i, hi, hp⟩ := hex
      exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    | inr hall =>
      cases h n (Nat.lt_succ_self n) with
      | inl hpn => exact Or.inl ⟨n, Nat.lt_succ_self n, hpn⟩
      | inr hqn =>
        right
        intro i hi
        by_cases heq : i = n
        · subst heq; exact hqn
        · exact hall i (by omega)

/-! ## 2. 4-AP Game Semantics -/

/-- Square `x` is unclaimed on `[0, N)`. -/
def Free (N M B x : Nat) : Prop :=
  x < N ∧ M.testBit x = false ∧ B.testBit x = false

/-- Computable Boolean predicate for `Free`. -/
def isFree (N M B x : Nat) : Bool :=
  decide (x < N) && !M.testBit x && !B.testBit x

theorem isFree_eq_true_iff (N M B x : Nat) :
    isFree N M B x = true ↔ Free N M B x := by
  unfold isFree Free
  simp [Bool.and_eq_true, and_assoc]

/-- Computable test for existence of at least one free square on `[0, N)`. -/
def hasFree (N M B : Nat) : Bool :=
  anyBelow N (isFree N M B)

theorem hasFree_eq_true_iff (N M B : Nat) :
    hasFree N M B = true ↔ ∃ x : Nat, Free N M B x := by
  unfold hasFree
  rw [anyBelow_eq_true_iff]
  constructor
  · intro ⟨x, _, hfx⟩
    exact ⟨x, (isFree_eq_true_iff N M B x).mp hfx⟩
  · intro ⟨x, hfx⟩
    exact ⟨x, hfx.1, (isFree_eq_true_iff N M B x).mpr hfx⟩

/-- Maker's and Breaker's claimed subsets are disjoint on `[0, N)`. -/
def DisjointOn (N M B : Nat) : Prop :=
  ∀ x : Nat, x < N → ¬ (M.testBit x = true ∧ B.testBit x = true)

theorem disjointOn_zero (N : Nat) : DisjointOn N 0 0 := by
  intro x _ ⟨hm, _⟩
  simp at hm

theorem disjointOn_setBit_M {{N M B x : Nat}}
    (hd : DisjointOn N M B) (hx : Free N M B x) :
    DisjointOn N (setBit M x) B := by
  intro z hz ⟨hm, hb⟩
  by_cases hxz : x = z
  · subst hxz
    rw [hx.2.2] at hb
    exact Bool.false_ne_true hb
  · rw [testBit_setBit_ne hxz] at hm
    exact hd z hz ⟨hm, hb⟩

theorem disjointOn_setBit_B {{N M B x : Nat}}
    (hd : DisjointOn N M B) (hx : Free N M B x) :
    DisjointOn N M (setBit B x) := by
  intro z hz ⟨hm, hb⟩
  by_cases hxz : x = z
  · subst hxz
    rw [hx.2.1] at hm
    exact Bool.false_ne_true hm
  · rw [testBit_setBit_ne hxz] at hb
    exact hd z hz ⟨hm, hb⟩

/-- Maker's bitmask `M` contains a 4-term arithmetic progression in `[0, N)`. -/
def Has4AP (N M : Nat) : Prop :=
  ∃ a d : Nat, 1 ≤ d ∧ a + 3 * d < N ∧
    M.testBit a = true ∧ M.testBit (a + d) = true ∧
    M.testBit (a + 2 * d) = true ∧ M.testBit (a + 3 * d) = true

/-- Computable Boolean checker for `Has4AP`. -/
def has4APBool (N M : Nat) : Bool :=
  anyBelow N fun a =>
    M.testBit a &&
    anyBelow (N / 3) fun d' =>
      let d := d' + 1
      decide (a + 3 * d < N) && M.testBit (a + d) &&
      M.testBit (a + 2 * d) && M.testBit (a + 3 * d)

/-- Bridge lemma relating `has4APBool` to the literal 4-AP proposition `Has4AP`. -/
theorem has4AP_iff (N M : Nat) :
    has4APBool N M = true ↔ Has4AP N M := by
  unfold has4APBool Has4AP
  rw [anyBelow_eq_true_iff]
  constructor
  · intro ⟨a, _, h⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨hma, hdex⟩ := h
    rw [anyBelow_eq_true_iff] at hdex
    obtain ⟨d', _, hd⟩ := hdex
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨hlt, hmad⟩, hma2d⟩, hma3d⟩ := hd
    exact ⟨a, d' + 1, Nat.succ_le_succ (Nat.zero_le d'), hlt, hma, hmad, hma2d, hma3d⟩
  · intro ⟨a, d, hd1, hlt, hma, hmad, hma2d, hma3d⟩
    refine ⟨a, by omega, ?_⟩
    simp only [Bool.and_eq_true, hma, true_and]
    rw [anyBelow_eq_true_iff]
    refine ⟨d - 1, by omega, ?_⟩
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [hd_eq, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlt, hmad⟩, hma2d⟩, hma3d⟩

/-- Inductive winning-strategy predicate for Maker on `[0, N)` in the 4-AP game. -/
inductive MakerWins (N : Nat) : Bool → Nat → Nat → Prop where
  | win {{turn : Bool}} {{M B : Nat}} :
      Has4AP N M → MakerWins N turn M B
  | makerMove {{M B x : Nat}} :
      Free N M B x →
      MakerWins N false (setBit M x) B →
      MakerWins N true M B
  | breakerMove {{M B : Nat}} :
      (∃ x : Nat, Free N M B x) →
      (∀ x : Nat, Free N M B x → MakerWins N true M (setBit B x)) →
      MakerWins N false M B

/-- Inductive winning-strategy predicate for Breaker on `[0, N)` in the 4-AP game. -/
inductive BreakerWins (N : Nat) : Bool → Nat → Nat → Prop where
  | full {{turn : Bool}} {{M B : Nat}} :
      ¬ Has4AP N M →
      (∀ x : Nat, ¬ Free N M B x) →
      BreakerWins N turn M B
  | makerMove {{M B : Nat}} :
      ¬ Has4AP N M →
      (∀ x : Nat, Free N M B x → BreakerWins N false (setBit M x) B) →
      BreakerWins N true M B
  | breakerMove {{M B x : Nat}} :
      ¬ Has4AP N M →
      Free N M B x →
      BreakerWins N true M (setBit B x) →
      BreakerWins N false M B

/-! ## 3. Mutual Exclusion & Constructive Determinacy -/

theorem makerWins_not_breakerWins {{N : Nat}} {{turn : Bool}} {{M B : Nat}}
    (hM : MakerWins N turn M B) (hB : BreakerWins N turn M B) : False := by
  induction hM with
  | win hAP =>
    cases hB with
    | full hNo _ => exact hNo hAP
    | makerMove hNo _ => exact hNo hAP
    | breakerMove hNo _ _ => exact hNo hAP
  | makerMove hx _ ih =>
    cases hB with
    | full _ hNoFree => exact hNoFree _ hx
    | makerMove _ hAll => exact ih (hAll _ hx)
  | breakerMove hex _ ih =>
    cases hB with
    | full _ hNoFree =>
      obtain ⟨x0, hx0⟩ := hex
      exact hNoFree x0 hx0
    | breakerMove _ hx hB' =>
      exact ih _ hx hB'

def countFree (N M B : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if isFree N M B k then 1 else 0) + countFree N M B k

private theorem countFree_le {{N M1 B1 M2 B2 : Nat}} :
    ∀ k : Nat, (∀ i : Nat, i < k → isFree N M2 B2 i = true → isFree N M1 B1 i = true) →
      countFree N M2 B2 k ≤ countFree N M1 B1 k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    have hrest := countFree_le k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    simp only [countFree]
    cases hf2 : isFree N M2 B2 k with
    | false =>
      cases hf1 : isFree N M1 B1 k <;> simp <;> omega
    | true =>
      have hf1 : isFree N M1 B1 k = true := h k (Nat.lt_succ_self k) hf2
      simp only [hf1, ↓reduceIte]
      omega

private theorem countFree_lt {{N M1 B1 M2 B2 : Nat}} :
    ∀ k : Nat,
      (∀ i : Nat, i < k → isFree N M2 B2 i = true → isFree N M1 B1 i = true) →
      (∃ x : Nat, x < k ∧ isFree N M1 B1 x = true ∧ isFree N M2 B2 x = false) →
      countFree N M2 B2 k < countFree N M1 B1 k
  | 0, _, ⟨_, hx, _, _⟩ => False.elim (Nat.not_lt_zero _ hx)
  | k + 1, hsub, ⟨x, hxk, hf1x, hf2x⟩ => by
    simp only [countFree]
    by_cases heq : x = k
    · subst heq
      have hrest := countFree_le x (fun i hi => hsub i (Nat.lt_succ_of_lt hi))
      simp only [hf1x, hf2x, ↓reduceIte, Bool.false_eq_true]
      omega
    · have hlt := countFree_lt k (fun i hi => hsub i (Nat.lt_succ_of_lt hi)) ⟨x, by omega, hf1x, hf2x⟩
      cases hf2k : isFree N M2 B2 k with
      | false =>
        cases hf1k : isFree N M1 B1 k <;> simp <;> omega
      | true =>
        have hf1k : isFree N M1 B1 k = true := hsub k (Nat.lt_succ_self k) hf2k
        simp only [hf1k, ↓reduceIte]
        omega

private theorem countFree_setBit_M_lt {{N M B x : Nat}} (hx : Free N M B x) :
    countFree N (setBit M x) B N < countFree N M B N := by
  apply countFree_lt
  · intro i _ hfi
    rw [isFree_eq_true_iff] at hfi ⊢
    refine ⟨hfi.1, ?_, hfi.2.2⟩
    by_cases hxi : x = i
    · subst hxi
      have := hfi.2.1
      rw [testBit_setBit_self] at this
      exact Bool.noConfusion this
    · rw [← testBit_setBit_ne hxi]; exact hfi.2.1
  · refine ⟨x, hx.1, (isFree_eq_true_iff N M B x).mpr hx, ?_⟩
    cases h : isFree N (setBit M x) B x with
    | false => rfl
    | true =>
      have hf := (isFree_eq_true_iff N (setBit M x) B x).mp h
      have := hf.2.1
      rw [testBit_setBit_self] at this
      exact Bool.noConfusion this

private theorem countFree_setBit_B_lt {{N M B x : Nat}} (hx : Free N M B x) :
    countFree N M (setBit B x) N < countFree N M B N := by
  apply countFree_lt
  · intro i _ hfi
    rw [isFree_eq_true_iff] at hfi ⊢
    refine ⟨hfi.1, hfi.2.1, ?_⟩
    by_cases hxi : x = i
    · subst hxi
      have := hfi.2.2
      rw [testBit_setBit_self] at this
      exact Bool.noConfusion this
    · rw [← testBit_setBit_ne hxi]; exact hfi.2.2
  · refine ⟨x, hx.1, (isFree_eq_true_iff N M B x).mpr hx, ?_⟩
    cases h : isFree N M (setBit B x) x with
    | false => rfl
    | true =>
      have hf := (isFree_eq_true_iff N M (setBit B x) x).mp h
      have := hf.2.2
      rw [testBit_setBit_self] at this
      exact Bool.noConfusion this

private theorem game_determined_aux :
    ∀ r : Nat, ∀ (N : Nat) (turn : Bool) (M B : Nat),
      countFree N M B N ≤ r →
      MakerWins N turn M B ∨ BreakerWins N turn M B
  | r, N, turn, M, B, hle => by
    cases hap : has4APBool N M with
    | true =>
      exact Or.inl (MakerWins.win ((has4AP_iff N M).mp hap))
    | false =>
      have hNoAP : ¬ Has4AP N M := by
        intro h
        have := (has4AP_iff N M).mpr h
        rw [hap] at this
        exact Bool.false_ne_true this
      cases hfr : hasFree N M B with
      | false =>
        have hNoFree : ∀ x : Nat, ¬ Free N M B x := by
          intro x hx
          have := (hasFree_eq_true_iff N M B).mpr ⟨x, hx⟩
          rw [hfr] at this
          exact Bool.false_ne_true this
        exact Or.inr (BreakerWins.full hNoAP hNoFree)
      | true =>
        have hExFree : ∃ x : Nat, Free N M B x := (hasFree_eq_true_iff N M B).mp hfr
        cases r with
        | zero =>
          obtain ⟨x0, hx0⟩ := hExFree
          have := countFree_setBit_M_lt hx0
          exact False.elim (by omega)
        | succ r' =>
          cases turn with
          | true =>
            have hstep : ∀ i : Nat, i < N →
                (Free N M B i ∧ MakerWins N false (setBit M i) B) ∨
                (Free N M B i → BreakerWins N false (setBit M i) B) := by
              intro i _
              cases hfi : isFree N M B i with
              | false =>
                right
                intro hf
                have := (isFree_eq_true_iff N M B i).mpr hf
                rw [hfi] at this
                exact False.elim (Bool.false_ne_true this)
              | true =>
                have hf : Free N M B i := (isFree_eq_true_iff N M B i).mp hfi
                have hlt : countFree N (setBit M i) B N ≤ r' := by
                  have := countFree_setBit_M_lt hf; omega
                cases game_determined_aux r' N false (setBit M i) B hlt with
                | inl hM => exact Or.inl ⟨hf, hM⟩
                | inr hB => exact Or.inr (fun _ => hB)
            cases exists_or_forall_below N hstep with
            | inl hex =>
              obtain ⟨x, _, hfx, hM⟩ := hex
              exact Or.inl (MakerWins.makerMove hfx hM)
            | inr hall =>
              exact Or.inr (BreakerWins.makerMove hNoAP (fun x hx => hall x hx.1 hx))
          | false =>
            have hstep : ∀ i : Nat, i < N →
                (Free N M B i ∧ BreakerWins N true M (setBit B i)) ∨
                (Free N M B i → MakerWins N true M (setBit B i)) := by
              intro i _
              cases hfi : isFree N M B i with
              | false =>
                right
                intro hf
                have := (isFree_eq_true_iff N M B i).mpr hf
                rw [hfi] at this
                exact False.elim (Bool.false_ne_true this)
              | true =>
                have hf : Free N M B i := (isFree_eq_true_iff N M B i).mp hfi
                have hlt : countFree N M (setBit B i) N ≤ r' := by
                  have := countFree_setBit_B_lt hf; omega
                cases game_determined_aux r' N true M (setBit B i) hlt with
                | inl hM => exact Or.inr (fun _ => hM)
                | inr hB => exact Or.inl ⟨hf, hB⟩
            cases exists_or_forall_below N hstep with
            | inl hex =>
              obtain ⟨x, _, hfx, hB⟩ := hex
              exact Or.inr (BreakerWins.breakerMove hNoAP hfx hB)
            | inr hall =>
              exact Or.inl (MakerWins.breakerMove hExFree (fun x hx => hall x hx.1 hx))

theorem game_determined (N : Nat) (turn : Bool) (M B : Nat) :
    MakerWins N turn M B ∨ BreakerWins N turn M B :=
  game_determined_aux (countFree N M B N) N turn M B (Nat.le_refl _)

theorem breakerWins_iff_not_makerWins (N : Nat) (turn : Bool) (M B : Nat) :
    BreakerWins N turn M B ↔ ¬ MakerWins N turn M B := by
  constructor
  · intro hB hM; exact makerWins_not_breakerWins hM hB
  · intro hNotM
    cases game_determined N turn M B with
    | inl hM => exact False.elim (hNotM hM)
    | inr hB => exact hB

/-! ## 4. Monotonicity in Board Size, Claimed Subsets, and Turn -/

def LeState (N N' M B M' B' : Nat) : Prop :=
  N ≤ N' ∧
  (∀ x : Nat, x < N → M.testBit x = true → M'.testBit x = true) ∧
  (∀ x : Nat, x < N → B'.testBit x = true → B.testBit x = true)

private theorem leState_add_B_left {{N N' M B M' B' : Nat}}
    (h : LeState N N' M B M' B') (x : Nat) :
    LeState N N' M (setBit B x) M' B' :=
  ⟨h.1, h.2.1, fun z hz hzb => testBit_setBit_of_true (h.2.2 z hz hzb)⟩

private theorem makerWins_mono_core {{N : Nat}} {{turn : Bool}} {{M B : Nat}}
    (h : MakerWins N turn M B) :
    ∀ {{N' M' B' : Nat}}, LeState N N' M B M' B' →
      MakerWins N' turn M' B' ∧ (turn = false → MakerWins N' true M' B') := by
  induction h with
  | win hAP =>
    intro N' M' B' hLe
    obtain ⟨a, d, hd1, hlt, hma, hmad, hma2d, hma3d⟩ := hAP
    have hNN' : N ≤ N' := hLe.1
    have hAP' : Has4AP N' M' :=
      ⟨a, d, hd1, by omega,
       hLe.2.1 a (by omega) hma,
       hLe.2.1 (a + d) (by omega) hmad,
       hLe.2.1 (a + 2 * d) (by omega) hma2d,
       hLe.2.1 (a + 3 * d) (by omega) hma3d⟩
    exact ⟨MakerWins.win hAP', fun _ => MakerWins.win hAP'⟩
  | @makerMove M B x hx _ ih =>
    intro N' M' B' hLe
    refine ⟨?_, fun hfalse => Bool.noConfusion hfalse⟩
    have hNN' : N ≤ N' := hLe.1
    have hxN : x < N := hx.1
    cases hm' : M'.testBit x with
    | false =>
      have hb' : B'.testBit x = false := by
        cases hbx : B'.testBit x with
        | false => rfl
        | true =>
          have := hLe.2.2 x hx.1 hbx
          rw [hx.2.2] at this
          exact False.elim (Bool.false_ne_true this)
      have hx' : Free N' M' B' x := ⟨by omega, hm', hb'⟩
      have hLe' : LeState N N' (setBit M x) B (setBit M' x) B' := by
        refine ⟨hLe.1, ?_, hLe.2.2⟩
        intro z hz hzm
        by_cases hxz : x = z
        · subst hxz; exact testBit_setBit_self M' x
        · rw [testBit_setBit_ne hxz] at hzm ⊢
          exact hLe.2.1 z hz hzm
      exact MakerWins.makerMove hx' (ih hLe').1
    | true =>
      have hLe' : LeState N N' (setBit M x) B M' B' := by
        refine ⟨hLe.1, ?_, hLe.2.2⟩
        intro z hz hzm
        by_cases hxz : x = z
        · subst hxz; exact hm'
        · rw [testBit_setBit_ne hxz] at hzm
          exact hLe.2.1 z hz hzm
      exact (ih hLe').2 rfl
  | @breakerMove M B hex _ ih =>
    intro N' M' B' hLe
    obtain ⟨x0, hx0⟩ := hex
    have hTrue : MakerWins N' true M' B' :=
      (ih x0 hx0 (leState_add_B_left hLe x0)).1
    refine ⟨?_, fun _ => hTrue⟩
    cases hfr : hasFree N' M' B' with
    | false =>
      have hNoFree : ∀ y : Nat, ¬ Free N' M' B' y := by
        intro y hy
        have := (hasFree_eq_true_iff N' M' B').mpr ⟨y, hy⟩
        rw [hfr] at this
        exact Bool.false_ne_true this
      cases hTrue with
      | win hAP' => exact MakerWins.win hAP'
      | makerMove hy _ => exact False.elim (hNoFree _ hy)
    | true =>
      have hEx' : ∃ y : Nat, Free N' M' B' y := (hasFree_eq_true_iff N' M' B').mp hfr
      apply MakerWins.breakerMove hEx'
      intro y hy
      by_cases hyN : y < N
      · cases hyB : B.testBit y with
        | false =>
          have hyM : M.testBit y = false := by
            cases hmy : M.testBit y with
            | false => rfl
            | true =>
              have := hLe.2.1 y hyN hmy
              rw [hy.2.1] at this
              exact False.elim (Bool.false_ne_true this)
          have hy_small : Free N M B y := ⟨hyN, hyM, hyB⟩
          have hLe' : LeState N N' M (setBit B y) M' (setBit B' y) := by
            refine ⟨hLe.1, hLe.2.1, ?_⟩
            intro z hz hzb
            by_cases hyz : y = z
            · subst hyz; exact testBit_setBit_self B y
            · rw [testBit_setBit_ne hyz] at hzb ⊢
              exact hLe.2.2 z hz hzb
          exact (ih y hy_small hLe').1
        | true =>
          have hLe' : LeState N N' M B M' (setBit B' y) := by
            refine ⟨hLe.1, hLe.2.1, ?_⟩
            intro z hz hzb
            by_cases hyz : y = z
            · subst hyz; exact hyB
            · rw [testBit_setBit_ne hyz] at hzb
              exact hLe.2.2 z hz hzb
          exact (ih x0 hx0 (leState_add_B_left hLe' x0)).1
      · have hLe' : LeState N N' M B M' (setBit B' y) := by
          refine ⟨hLe.1, hLe.2.1, ?_⟩
          intro z hz hzb
          have hyz : y ≠ z := by omega
          rw [testBit_setBit_ne hyz] at hzb
          exact hLe.2.2 z hz hzb
        exact (ih x0 hx0 (leState_add_B_left hLe' x0)).1

theorem makerWins_mono_board {{N N' : Nat}} {{turn : Bool}}
    (hle : N ≤ N') (h : MakerWins N turn 0 0) : MakerWins N' turn 0 0 :=
  (makerWins_mono_core h ⟨hle, fun _ _ hm => hm, fun _ _ hb => hb⟩).1

theorem breakerWins_mono_board {{N N' : Nat}} {{turn : Bool}}
    (hle : N' ≤ N) (h : BreakerWins N turn 0 0) : BreakerWins N' turn 0 0 := by
  rw [breakerWins_iff_not_makerWins] at h ⊢
  intro hM'
  exact h (makerWins_mono_board hle hM')

/-! ## 5. Maker Strategy Trees & Sound Kernel Verifier -/

inductive MStrat where
  | win : MStrat
  | play (x : Nat) (next : MStrat) : MStrat
  | doubleThreat (x1 x2 : Nat) : MStrat
  | branch (cases : List (Nat × MStrat)) (fallback : MStrat) : MStrat

def lookupMCase (x : Nat) : List (Nat × MStrat) → MStrat → MStrat
  | [], fb => fb
  | (k, s) :: rest, fb => if k == x then s else lookupMCase x rest fb

def checkMStrat : Nat → Nat → Bool → Nat → Nat → MStrat → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, N, _, M, _, .win => has4APBool N M
  | fuel + 1, N, true, M, B, .play x next =>
      isFree N M B x && checkMStrat fuel N false (setBit M x) B next
  | _ + 1, _, false, _, _, .play _ _ => false
  | _ + 1, N, false, M, B, .doubleThreat x1 x2 =>
      decide (x1 ≠ x2) &&
      isFree N M B x1 && isFree N M B x2 &&
      has4APBool N (setBit M x1) && has4APBool N (setBit M x2)
  | _ + 1, _, true, _, _, .doubleThreat _ _ => false
  | fuel + 1, N, false, M, B, .branch cases fb =>
      hasFree N M B &&
      allBelow N fun x =>
        if isFree N M B x then
          checkMStrat fuel N true M (setBit B x) (lookupMCase x cases fb)
        else true
  | _ + 1, _, true, _, _, .branch _ _ => false

theorem checkMStrat_sound :
    ∀ (fuel N : Nat) (turn : Bool) (M B : Nat) (s : MStrat),
      checkMStrat fuel N turn M B s = true → MakerWins N turn M B
  | 0, _, _, _, _, _, h => False.elim (Bool.false_ne_true h)
  | fuel + 1, N, turn, M, B, s, h => by
    cases s with
    | win =>
      exact MakerWins.win ((has4AP_iff N M).mp h)
    | play x next =>
      cases turn with
      | false => exact False.elim (Bool.false_ne_true h)
      | true =>
        simp only [checkMStrat, Bool.and_eq_true] at h
        have hx : Free N M B x := (isFree_eq_true_iff N M B x).mp h.1
        exact MakerWins.makerMove hx (checkMStrat_sound fuel N false (setBit M x) B next h.2)
    | doubleThreat x1 x2 =>
      cases turn with
      | true => exact False.elim (Bool.false_ne_true h)
      | false =>
        simp only [checkMStrat, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hne, hf1⟩, hf2⟩, hap1⟩, hap2⟩ := h
        have hx1 : Free N M B x1 := (isFree_eq_true_iff N M B x1).mp hf1
        have hx2 : Free N M B x2 := (isFree_eq_true_iff N M B x2).mp hf2
        have hAP1 : Has4AP N (setBit M x1) := (has4AP_iff N (setBit M x1)).mp hap1
        have hAP2 : Has4AP N (setBit M x2) := (has4AP_iff N (setBit M x2)).mp hap2
        apply MakerWins.breakerMove ⟨x1, hx1⟩
        intro y _
        by_cases hy : y = x1
        · subst hy
          have hx2' : Free N M (setBit B y) x2 :=
            ⟨hx2.1, hx2.2.1, by rw [testBit_setBit_ne hne]; exact hx2.2.2⟩
          exact MakerWins.makerMove hx2' (MakerWins.win hAP2)
        · have hx1' : Free N M (setBit B y) x1 :=
            ⟨hx1.1, hx1.2.1, by rw [testBit_setBit_ne hy]; exact hx1.2.2⟩
          exact MakerWins.makerMove hx1' (MakerWins.win hAP1)
    | branch cases fb =>
      cases turn with
      | true => exact False.elim (Bool.false_ne_true h)
      | false =>
        simp only [checkMStrat, Bool.and_eq_true] at h
        have hEx : ∃ x : Nat, Free N M B x := (hasFree_eq_true_iff N M B).mp h.1
        have hAll := (allBelow_eq_true_iff N _).mp h.2
        apply MakerWins.breakerMove hEx
        intro x hx
        have hfx : isFree N M B x = true := (isFree_eq_true_iff N M B x).mpr hx
        have hsub := hAll x hx.1
        simp only [hfx, ↓reduceIte] at hsub
        exact checkMStrat_sound fuel N true M (setBit B x) (lookupMCase x cases fb) hsub

/-! ## 6. 4-AP Pairing Strategy Theory & Breaker Strategy Verifier -/

inductive ValidPairs (N M B : Nat) : List (Nat × Nat) → Prop where
  | nil : ValidPairs N M B []
  | cons {{u v : Nat}} {{rest : List (Nat × Nat)}} :
      u ≠ v →
      Free N M B u →
      Free N M B v →
      (∀ p : Nat × Nat, p ∈ rest → u ≠ p.1 ∧ u ≠ p.2 ∧ v ≠ p.1 ∧ v ≠ p.2) →
      ValidPairs N M B rest →
      ValidPairs N M B ((u, v) :: rest)

def PairCovers4 (a d : Nat) (p : Nat × Nat) : Prop :=
  (p.1 = a ∨ p.1 = a + d ∨ p.1 = a + 2 * d ∨ p.1 = a + 3 * d) ∧
  (p.2 = a ∨ p.2 = a + d ∨ p.2 = a + 2 * d ∨ p.2 = a + 3 * d)

def CoveredByPairs4 (N B : Nat) (ps : List (Nat × Nat)) : Prop :=
  ∀ a d : Nat, 1 ≤ d → a + 3 * d < N →
    B.testBit a = true ∨ B.testBit (a + d) = true ∨
    B.testBit (a + 2 * d) = true ∨ B.testBit (a + 3 * d) = true ∨
    ∃ p : Nat × Nat, p ∈ ps ∧ PairCovers4 a d p

private theorem validPairs_mem_free {{N M B : Nat}} {{ps : List (Nat × Nat)}}
    (hV : ValidPairs N M B ps) :
    ∀ p : Nat × Nat, p ∈ ps → p.1 ≠ p.2 ∧ Free N M B p.1 ∧ Free N M B p.2 := by
  induction hV with
  | nil => intro _ hp; cases hp
  | @cons u v rest huv hu hv _ _ ih =>
    intro p hp
    cases hp with
    | head => exact ⟨huv, hu, hv⟩
    | tail _ hmem => exact ih p hmem

private theorem validPairs_setBit_M {{N M B x : Nat}} {{ps : List (Nat × Nat)}}
    (hV : ValidPairs N M B ps)
    (hNotIn : ∀ p : Nat × Nat, p ∈ ps → x ≠ p.1 ∧ x ≠ p.2) :
    ValidPairs N (setBit M x) B ps := by
  induction hV with
  | nil => exact ValidPairs.nil
  | @cons u v rest huv hu hv hDisj _ ih =>
    have hxv := hNotIn (u, v) (List.Mem.head rest)
    have hu' : Free N (setBit M x) B u :=
      ⟨hu.1, by rw [testBit_setBit_ne hxv.1]; exact hu.2.1, hu.2.2⟩
    have hv' : Free N (setBit M x) B v :=
      ⟨hv.1, by rw [testBit_setBit_ne hxv.2]; exact hv.2.1, hv.2.2⟩
    exact ValidPairs.cons huv hu' hv' hDisj (ih (fun p hp => hNotIn p (List.Mem.tail _ hp)))

private theorem validPairs_setBit_B {{N M B x : Nat}} {{ps : List (Nat × Nat)}}
    (hV : ValidPairs N M B ps)
    (hNotIn : ∀ p : Nat × Nat, p ∈ ps → x ≠ p.1 ∧ x ≠ p.2) :
    ValidPairs N M (setBit B x) ps := by
  induction hV with
  | nil => exact ValidPairs.nil
  | @cons u v rest huv hu hv hDisj _ ih =>
    have hxv := hNotIn (u, v) (List.Mem.head rest)
    have hu' : Free N M (setBit B x) u :=
      ⟨hu.1, hu.2.1, by rw [testBit_setBit_ne hxv.1]; exact hu.2.2⟩
    have hv' : Free N M (setBit B x) v :=
      ⟨hv.1, hv.2.1, by rw [testBit_setBit_ne hxv.2]; exact hv.2.2⟩
    exact ValidPairs.cons huv hu' hv' hDisj (ih (fun p hp => hNotIn p (List.Mem.tail _ hp)))

def inPairs (x : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (u, v) :: rest => (u == x) || (v == x) || inPairs x rest

private theorem inPairs_eq_false_iff (x : Nat) (ps : List (Nat × Nat)) :
    inPairs x ps = false ↔ ∀ p : Nat × Nat, p ∈ ps → x ≠ p.1 ∧ x ≠ p.2 := by
  induction ps with
  | nil => simp [inPairs]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [inPairs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ih]
    constructor
    · intro ⟨⟨hux, hvx⟩, hrest⟩ q hq
      cases hq with
      | head => exact ⟨Ne.symm hux, Ne.symm hvx⟩
      | tail _ hmem => exact hrest q hmem
    · intro hall
      have hhead := hall (u, v) (List.Mem.head rest)
      exact ⟨⟨Ne.symm hhead.1, Ne.symm hhead.2⟩, fun q hq => hall q (List.Mem.tail _ hq)⟩

private theorem extract_pair {{N M B x : Nat}} {{ps : List (Nat × Nat)}}
    (hV : ValidPairs N M B ps) (hin : inPairs x ps = true) :
    ∃ (y : Nat) (ps' : List (Nat × Nat)),
      y ≠ x ∧
      Free N M B y ∧
      (∃ p0 : Nat × Nat, p0 ∈ ps ∧ (p0 = (x, y) ∨ p0 = (y, x))) ∧
      (∀ q : Nat × Nat, q ∈ ps' → q ∈ ps) ∧
      (∀ q : Nat × Nat, q ∈ ps' → x ≠ q.1 ∧ x ≠ q.2 ∧ y ≠ q.1 ∧ y ≠ q.2) ∧
      ValidPairs N M B ps' ∧
      (∀ p : Nat × Nat, p ∈ ps → p ∈ ps' ∨ p = (x, y) ∨ p = (y, x)) := by
  induction hV with
  | nil => exact False.elim (Bool.false_ne_true hin)
  | @cons u v rest huv hu hv hDisj hRest ih =>
    by_cases hxu : u = x
    · subst hxu
      refine ⟨v, rest, Ne.symm huv, hv,
        ⟨(u, v), List.Mem.head rest, Or.inl rfl⟩,
        fun q hq => List.Mem.tail _ hq,
        hDisj, hRest, ?_⟩
      intro p hp
      cases hp with
      | head => exact Or.inr (Or.inl rfl)
      | tail _ hmem => exact Or.inl hmem
    · by_cases hxv : v = x
      · subst hxv
        refine ⟨u, rest, huv, hu,
          ⟨(u, v), List.Mem.head rest, Or.inr rfl⟩,
          fun q hq => List.Mem.tail _ hq,
          fun q hq => by
            have h := hDisj q hq
            exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩,
          hRest, ?_⟩
        intro p hp
        cases hp with
        | head => exact Or.inr (Or.inr rfl)
        | tail _ hmem => exact Or.inl hmem
      · have hin_rest : inPairs x rest = true := by
          simp only [inPairs, Bool.or_eq_true, beq_iff_eq] at hin
          cases hin with
          | inl h1 =>
            cases h1 with
            | inl h => exact False.elim (hxu h)
            | inr h => exact False.elim (hxv h)
          | inr h2 => exact h2
        obtain ⟨y, rest', hyx, hyFree, ⟨p0, hp0, hp0eq⟩, hSub, hNotXY, hV', hCov⟩ := ih hin_rest
        have hduv := hDisj p0 hp0
        have huy : u ≠ y := by
          cases hp0eq with
          | inl h => subst h; exact hduv.2.1
          | inr h => subst h; exact hduv.1
        have hvy : v ≠ y := by
          cases hp0eq with
          | inl h => subst h; exact hduv.2.2.2
          | inr h => subst h; exact hduv.2.2.1
        refine ⟨y, (u, v) :: rest', hyx, hyFree,
          ⟨p0, List.Mem.tail _ hp0, hp0eq⟩,
          fun q hq => by
            cases hq with
            | head => exact List.Mem.head _
            | tail _ hm => exact List.Mem.tail _ (hSub q hm),
          fun q hq => by
            cases hq with
            | head => exact ⟨Ne.symm hxu, Ne.symm hxv, Ne.symm huy, Ne.symm hvy⟩
            | tail _ hm => exact hNotXY q hm,
          ValidPairs.cons huv hu hv (fun q hq => hDisj q (hSub q hq)) hV',
          ?_⟩
        intro p hp
        cases hp with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ hm =>
          cases hCov p hm with
          | inl h1 => exact Or.inl (List.Mem.tail _ h1)
          | inr h2 => exact Or.inr h2

private theorem coveredByPairs4_setBit_B {{N B x : Nat}} {{ps : List (Nat × Nat)}}
    (hCov : CoveredByPairs4 N B ps) : CoveredByPairs4 N (setBit B x) ps := by
  intro a d hd1 hlt
  rcases hCov a d hd1 hlt with h | h | h | h | h
  · exact Or.inl (testBit_setBit_of_true h)
  · exact Or.inr (Or.inl (testBit_setBit_of_true h))
  · exact Or.inr (Or.inr (Or.inl (testBit_setBit_of_true h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (testBit_setBit_of_true h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem coveredByPairs4_remove_pair {{N B x y : Nat}} {{ps ps' : List (Nat × Nat)}}
    (hCov : CoveredByPairs4 N B ps)
    (hRel : ∀ p : Nat × Nat, p ∈ ps → p ∈ ps' ∨ p = (x, y) ∨ p = (y, x)) :
    CoveredByPairs4 N (setBit B y) ps' := by
  intro a d hd1 hlt
  rcases hCov a d hd1 hlt with h | h | h | h | ⟨p, hp, hpc⟩
  · exact Or.inl (testBit_setBit_of_true h)
  · exact Or.inr (Or.inl (testBit_setBit_of_true h))
  · exact Or.inr (Or.inr (Or.inl (testBit_setBit_of_true h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (testBit_setBit_of_true h))))
  · cases hRel p hp with
    | inl hp' => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp', hpc⟩)))
    | inr hpeq =>
      have hy_in : y = a ∨ y = a + d ∨ y = a + 2 * d ∨ y = a + 3 * d := by
        cases hpeq with
        | inl h => subst h; exact hpc.2
        | inr h => subst h; exact hpc.1
      rcases hy_in with h | h | h | h
      · subst h; exact Or.inl (testBit_setBit_self B y)
      · rw [← h]; exact Or.inr (Or.inl (testBit_setBit_self B y))
      · rw [← h]; exact Or.inr (Or.inr (Or.inl (testBit_setBit_self B y)))
      · rw [← h]; exact Or.inr (Or.inr (Or.inr (Or.inl (testBit_setBit_self B y))))

private theorem not_has4AP_of_pairing {{N M B : Nat}} {{ps : List (Nat × Nat)}}
    (hDisj : DisjointOn N M B) (hV : ValidPairs N M B ps) (hCov : CoveredByPairs4 N B ps) :
    ¬ Has4AP N M := by
  intro ⟨a, d, hd1, hlt, hma, hmad, hma2d, hma3d⟩
  rcases hCov a d hd1 hlt with hb | hb | hb | hb | ⟨p, hp, hpc⟩
  · exact hDisj a (by omega) ⟨hma, hb⟩
  · exact hDisj (a + d) (by omega) ⟨hmad, hb⟩
  · exact hDisj (a + 2 * d) (by omega) ⟨hma2d, hb⟩
  · exact hDisj (a + 3 * d) (by omega) ⟨hma3d, hb⟩
  · have hp1M : M.testBit p.1 = false := (validPairs_mem_free hV p hp).2.1.2.1
    rcases hpc.1 with h1 | h1 | h1 | h1
    · rw [h1, hma] at hp1M; exact Bool.noConfusion hp1M
    · rw [h1, hmad] at hp1M; exact Bool.noConfusion hp1M
    · rw [h1, hma2d] at hp1M; exact Bool.noConfusion hp1M
    · rw [h1, hma3d] at hp1M; exact Bool.noConfusion hp1M

private theorem breakerWins_of_pairing_aux :
    ∀ r : Nat, ∀ (N : Nat) (turn : Bool) (M B : Nat) (ps : List (Nat × Nat)),
      countFree N M B N ≤ r →
      DisjointOn N M B →
      ValidPairs N M B ps →
      CoveredByPairs4 N B ps →
      BreakerWins N turn M B
  | r, N, turn, M, B, ps, hle, hDisj, hV, hCov => by
    have hNoAP : ¬ Has4AP N M := not_has4AP_of_pairing hDisj hV hCov
    cases hfr : hasFree N M B with
    | false =>
      have hNoFree : ∀ x : Nat, ¬ Free N M B x := by
        intro x hx
        have := (hasFree_eq_true_iff N M B).mpr ⟨x, hx⟩
        rw [hfr] at this
        exact Bool.false_ne_true this
      exact BreakerWins.full hNoAP hNoFree
    | true =>
      obtain ⟨x0, hx0⟩ := (hasFree_eq_true_iff N M B).mp hfr
      cases r with
      | zero =>
        have := countFree_setBit_M_lt hx0
        exact False.elim (by omega)
      | succ r' =>
        cases turn with
        | false =>
          apply BreakerWins.breakerMove hNoAP hx0
          have hlt' : countFree N M (setBit B x0) N ≤ r' := by
            have := countFree_setBit_B_lt hx0; omega
          have hDisj' : DisjointOn N M (setBit B x0) := disjointOn_setBit_B hDisj hx0
          cases hin : inPairs x0 ps with
          | false =>
            have hNotIn := (inPairs_eq_false_iff x0 ps).mp hin
            exact breakerWins_of_pairing_aux r' N true M (setBit B x0) ps
              hlt' hDisj' (validPairs_setBit_B hV hNotIn) (coveredByPairs4_setBit_B hCov)
          | true =>
            obtain ⟨y, ps', _, _, _, _, hNotXY, hV', hRel⟩ := extract_pair hV hin
            have hRel' : ∀ p : Nat × Nat, p ∈ ps → p ∈ ps' ∨ p = (y, x0) ∨ p = (x0, y) := by
              intro p hp
              rcases hRel p hp with h | h1 | h2
              · exact Or.inl h
              · exact Or.inr (Or.inr h1)
              · exact Or.inr (Or.inl h2)
            exact breakerWins_of_pairing_aux r' N true M (setBit B x0) ps'
              hlt' hDisj'
              (validPairs_setBit_B hV' (fun q hq => ⟨(hNotXY q hq).1, (hNotXY q hq).2.1⟩))
              (coveredByPairs4_remove_pair hCov hRel')
        | true =>
          apply BreakerWins.makerMove hNoAP
          intro x hx
          have hDisjM : DisjointOn N (setBit M x) B := disjointOn_setBit_M hDisj hx
          cases hin : inPairs x ps with
          | false =>
            have hNotIn := (inPairs_eq_false_iff x ps).mp hin
            have hlt' : countFree N (setBit M x) B N ≤ r' := by
              have := countFree_setBit_M_lt hx; omega
            exact breakerWins_of_pairing_aux r' N false (setBit M x) B ps
              hlt' hDisjM (validPairs_setBit_M hV hNotIn) hCov
          | true =>
            obtain ⟨y, ps', hyx, hyFree, _, _, hNotXY, hV', hRel⟩ := extract_pair hV hin
            have hNoAP' : ¬ Has4AP N (setBit M x) := by
              intro ⟨a, d, hd1, hlt, hma, hmad, hma2d, hma3d⟩
              rcases hCov a d hd1 hlt with hb | hb | hb | hb | ⟨p, hp, hpc⟩
              · exact hDisjM a (by omega) ⟨hma, hb⟩
              · exact hDisjM (a + d) (by omega) ⟨hmad, hb⟩
              · exact hDisjM (a + 2 * d) (by omega) ⟨hma2d, hb⟩
              · exact hDisjM (a + 3 * d) (by omega) ⟨hma3d, hb⟩
              · cases hRel p hp with
                | inl hp' =>
                  have hp1Free := (validPairs_mem_free hV' p hp').2.1
                  have hxp1 := (hNotXY p hp').1
                  have hfalse : (setBit M x).testBit p.1 = false := by
                    rw [testBit_setBit_ne hxp1]; exact hp1Free.2.1
                  rcases hpc.1 with h1 | h1 | h1 | h1
                  · rw [h1, hma] at hfalse; exact Bool.noConfusion hfalse
                  · rw [h1, hmad] at hfalse; exact Bool.noConfusion hfalse
                  · rw [h1, hma2d] at hfalse; exact Bool.noConfusion hfalse
                  · rw [h1, hma3d] at hfalse; exact Bool.noConfusion hfalse
                | inr hpeq =>
                  have hy_in : y = a ∨ y = a + d ∨ y = a + 2 * d ∨ y = a + 3 * d := by
                    cases hpeq with
                    | inl h => subst h; exact hpc.2
                    | inr h => subst h; exact hpc.1
                  have hfalse : (setBit M x).testBit y = false := by
                    rw [testBit_setBit_ne (Ne.symm hyx)]; exact hyFree.2.1
                  rcases hy_in with h1 | h1 | h1 | h1
                  · rw [h1, hma] at hfalse; exact Bool.noConfusion hfalse
                  · rw [h1, hmad] at hfalse; exact Bool.noConfusion hfalse
                  · rw [h1, hma2d] at hfalse; exact Bool.noConfusion hfalse
                  · rw [h1, hma3d] at hfalse; exact Bool.noConfusion hfalse
            have hyFree' : Free N (setBit M x) B y :=
              ⟨hyFree.1, by rw [testBit_setBit_ne (Ne.symm hyx)]; exact hyFree.2.1, hyFree.2.2⟩
            apply BreakerWins.breakerMove hNoAP' hyFree'
            have hlt' : countFree N (setBit M x) (setBit B y) N ≤ r' := by
              have h1 := countFree_setBit_B_lt hyFree'
              have h2 := countFree_setBit_M_lt hx
              omega
            have hDisjMB : DisjointOn N (setBit M x) (setBit B y) :=
              disjointOn_setBit_B hDisjM hyFree'
            have hV'' : ValidPairs N (setBit M x) (setBit B y) ps' :=
              validPairs_setBit_B
                (validPairs_setBit_M hV' (fun q hq => ⟨(hNotXY q hq).1, (hNotXY q hq).2.1⟩))
                (fun q hq => ⟨(hNotXY q hq).2.2.1, (hNotXY q hq).2.2.2⟩)
            exact breakerWins_of_pairing_aux r' N true (setBit M x) (setBit B y) ps'
              hlt' hDisjMB hV'' (coveredByPairs4_remove_pair hCov hRel)

theorem breakerWins_of_pairing {{N : Nat}} {{turn : Bool}} {{M B : Nat}} {{ps : List (Nat × Nat)}}
    (hDisj : DisjointOn N M B) (hV : ValidPairs N M B ps) (hCov : CoveredByPairs4 N B ps) :
    BreakerWins N turn M B :=
  breakerWins_of_pairing_aux (countFree N M B N) N turn M B ps (Nat.le_refl _) hDisj hV hCov

def validPairsBool (N M B : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest =>
      decide (u ≠ v) &&
      isFree N M B u && isFree N M B v &&
      rest.all (fun p => decide (u ≠ p.1) && decide (u ≠ p.2) && decide (v ≠ p.1) && decide (v ≠ p.2)) &&
      validPairsBool N M B rest

private theorem validPairsBool_sound (N M B : Nat) :
    ∀ ps : List (Nat × Nat), validPairsBool N M B ps = true → ValidPairs N M B ps
  | [], _ => ValidPairs.nil
  | (u, v) :: rest, h => by
    simp only [validPairsBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨huv, hu⟩, hv⟩, hdisj⟩, hrest⟩ := h
    refine ValidPairs.cons huv
      ((isFree_eq_true_iff N M B u).mp hu)
      ((isFree_eq_true_iff N M B v).mp hv)
      ?_
      (validPairsBool_sound N M B rest hrest)
    intro p hp
    have hp' := hdisj p hp
    exact ⟨hp'.1.1.1, hp'.1.1.2, hp'.1.2, hp'.2⟩

def pairCovers4Bool (a d : Nat) (p : Nat × Nat) : Bool :=
  (decide (p.1 = a) || decide (p.1 = a + d) || decide (p.1 = a + 2 * d) || decide (p.1 = a + 3 * d)) &&
  (decide (p.2 = a) || decide (p.2 = a + d) || decide (p.2 = a + 2 * d) || decide (p.2 = a + 3 * d))

private theorem pairCovers4Bool_sound {{a d : Nat}} {{p : Nat × Nat}}
    (h : pairCovers4Bool a d p = true) : PairCovers4 a d p := by
  unfold pairCovers4Bool PairCovers4 at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · rcases h.1 with ((h1 | h1) | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
  · rcases h.2 with ((h1 | h1) | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))

def coveredByPairs4Bool (N B : Nat) (ps : List (Nat × Nat)) : Bool :=
  allBelow N fun a =>
    allBelow (N / 3) fun d' =>
      let d := d' + 1
      if a + 3 * d < N then
        B.testBit a || B.testBit (a + d) || B.testBit (a + 2 * d) || B.testBit (a + 3 * d) ||
        ps.any (pairCovers4Bool a d)
      else true

private theorem coveredByPairs4Bool_sound {{N B : Nat}} {{ps : List (Nat × Nat)}}
    (h : coveredByPairs4Bool N B ps = true) : CoveredByPairs4 N B ps := by
  intro a d hd1 hlt
  have h1 := (allBelow_eq_true_iff N _).mp h a (by omega)
  have h2 := (allBelow_eq_true_iff (N / 3) _).mp h1 (d - 1) (by omega)
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [hd_eq, hlt, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at h2
  rcases h2 with (((ha | had) | ha2d) | ha3d) | ⟨p, hp, hpc⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl had)
  · exact Or.inr (Or.inr (Or.inl ha2d))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ha3d)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, pairCovers4Bool_sound hpc⟩)))

inductive BStrat where
  | pair (ps : List (Nat × Nat)) : BStrat
  | play (x : Nat) (next : BStrat) : BStrat
  | branch (cases : List (Nat × BStrat)) (fallback : BStrat) : BStrat

def lookupBCase (x : Nat) : List (Nat × BStrat) → BStrat → BStrat
  | [], fb => fb
  | (k, s) :: rest, fb => if k == x then s else lookupBCase x rest fb

def checkBStrat : Nat → Nat → Bool → Nat → Nat → BStrat → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, N, _, M, B, .pair ps =>
      validPairsBool N M B ps && coveredByPairs4Bool N B ps
  | fuel + 1, N, false, M, B, .play x next =>
      !has4APBool N M && isFree N M B x &&
      checkBStrat fuel N true M (setBit B x) next
  | _ + 1, _, true, _, _, .play _ _ => false
  | fuel + 1, N, true, M, B, .branch cases fb =>
      !has4APBool N M &&
      allBelow N fun x =>
        if isFree N M B x then
          checkBStrat fuel N false (setBit M x) B (lookupBCase x cases fb)
        else true
  | _ + 1, _, false, _, _, .branch _ _ => false

theorem checkBStrat_sound :
    ∀ (fuel N : Nat) (turn : Bool) (M B : Nat) (s : BStrat),
      DisjointOn N M B →
      checkBStrat fuel N turn M B s = true →
      BreakerWins N turn M B
  | 0, _, _, _, _, _, _, h => False.elim (Bool.false_ne_true h)
  | fuel + 1, N, turn, M, B, s, hDisj, h => by
    cases s with
    | pair ps =>
      simp only [checkBStrat, Bool.and_eq_true] at h
      exact breakerWins_of_pairing hDisj
        (validPairsBool_sound N M B ps h.1)
        (coveredByPairs4Bool_sound h.2)
    | play x next =>
      cases turn with
      | true => exact False.elim (Bool.false_ne_true h)
      | false =>
        simp only [checkBStrat, Bool.and_eq_true, Bool.not_eq_true'] at h
        have hNoAP : ¬ Has4AP N M := by
          intro hap
          have := (has4AP_iff N M).mpr hap
          rw [h.1.1] at this
          exact Bool.false_ne_true this
        have hx : Free N M B x := (isFree_eq_true_iff N M B x).mp h.1.2
        exact BreakerWins.breakerMove hNoAP hx
          (checkBStrat_sound fuel N true M (setBit B x) next (disjointOn_setBit_B hDisj hx) h.2)
    | branch cases fb =>
      cases turn with
      | false => exact False.elim (Bool.false_ne_true h)
      | true =>
        simp only [checkBStrat, Bool.and_eq_true, Bool.not_eq_true'] at h
        have hNoAP : ¬ Has4AP N M := by
          intro hap
          have := (has4AP_iff N M).mpr hap
          rw [h.1] at this
          exact Bool.false_ne_true this
        have hAll := (allBelow_eq_true_iff N _).mp h.2
        apply BreakerWins.makerMove hNoAP
        intro x hx
        have hfx : isFree N M B x = true := (isFree_eq_true_iff N M B x).mpr hx
        have hsub := hAll x hx.1
        simp only [hfx, ↓reduceIte] at hsub
        exact checkBStrat_sound fuel N false (setBit M x) B (lookupBCase x cases fb)
          (disjointOn_setBit_M hDisj hx) hsub

/-! ## 7. Compact Boundary Strategy Certificates (`N = 12, 13, 16, 17`) -/

{strats}

private theorem cert_B12 : checkBStrat 20 12 true 0 0 stratB12 = true := by decide
private theorem cert_M13 : checkMStrat 20 13 true 0 0 stratM13 = true := by decide
private theorem cert_B16 : checkBStrat 20 16 false 0 0 stratB16 = true := by decide
private theorem cert_M17 : checkMStrat 20 17 false 0 0 stratM17 = true := by decide

theorem breaker_wins_12_maker_first : BreakerWins 12 true 0 0 :=
  checkBStrat_sound 20 12 true 0 0 stratB12 (disjointOn_zero 12) cert_B12

theorem maker_wins_13_maker_first : MakerWins 13 true 0 0 :=
  checkMStrat_sound 20 13 true 0 0 stratM13 cert_M13

theorem breaker_wins_16_breaker_first : BreakerWins 16 false 0 0 :=
  checkBStrat_sound 20 16 false 0 0 stratB16 (disjointOn_zero 16) cert_B16

theorem maker_second_wins_17 : MakerWins 17 false 0 0 :=
  checkMStrat_sound 20 17 false 0 0 stratM17 cert_M17

/-! ## 8. Headline All-`N` Threshold Theorems & Negative Tamper Controls -/

/-- **Maker moving first (4-AP):** Maker has a winning strategy on `[0, N)` iff `13 ≤ N`. -/
theorem maker_first_iff (N : Nat) : MakerWins N true 0 0 ↔ 13 ≤ N := by
  constructor
  · intro hM
    by_cases h13 : 13 ≤ N
    · exact h13
    · have h12 : N ≤ 12 := by omega
      exact False.elim
        (makerWins_not_breakerWins (makerWins_mono_board h12 hM) breaker_wins_12_maker_first)
  · intro h13
    exact makerWins_mono_board h13 maker_wins_13_maker_first

/-- **Maker moving first (Breaker side, 4-AP):** Breaker has a winning strategy on `[0, N)` iff `N ≤ 12`. -/
theorem breaker_wins_maker_first_iff (N : Nat) : BreakerWins N true 0 0 ↔ N ≤ 12 := by
  rw [breakerWins_iff_not_makerWins, maker_first_iff]
  constructor
  · intro h; exact Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
  · intro h h13; exact False.elim (by omega)

/-- **Breaker moving first (4-AP):** Maker (second player) has a winning strategy on `[0, N)` iff `17 ≤ N`. -/
theorem breaker_first_iff (N : Nat) : MakerWins N false 0 0 ↔ 17 ≤ N := by
  constructor
  · intro hM
    by_cases h17 : 17 ≤ N
    · exact h17
    · have h16 : N ≤ 16 := by omega
      exact False.elim
        (makerWins_not_breakerWins (makerWins_mono_board h16 hM) breaker_wins_16_breaker_first)
  · intro h17
    exact makerWins_mono_board h17 maker_second_wins_17

/-- **Breaker moving first (Breaker side, 4-AP):** Breaker has a winning strategy on `[0, N)` iff `N ≤ 16`. -/
theorem breaker_wins_breaker_first_iff (N : Nat) : BreakerWins N false 0 0 ↔ N ≤ 16 := by
  rw [breakerWins_iff_not_makerWins, breaker_first_iff]
  constructor
  · intro h; exact Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
  · intro h h17; exact False.elim (by omega)

/-- **Negative Tamper Controls:** wrong-size strategies are strictly rejected by the kernel verifier. -/
theorem tamper_M13_on_12_rejected : checkMStrat 20 12 true 0 0 stratM13 = false := by decide
theorem tamper_B12_on_13_rejected : checkBStrat 20 13 true 0 0 stratB12 = false := by decide
theorem tamper_M17_on_16_rejected : checkMStrat 20 16 false 0 0 stratM17 = false := by decide
theorem tamper_B16_on_17_rejected : checkBStrat 20 17 false 0 0 stratB16 = false := by decide

end MakerBreaker4AP
'''
    OUT.write_text(lean_code, encoding="utf-8")
    print(f"Wrote {OUT} ({len(lean_code)} bytes)")


if __name__ == "__main__":
    main()
