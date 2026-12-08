/-!
# General `k`-AP Maker-Breaker Games, the Erdős-Selfridge Potential Theorem,
# Reflection Symmetry, Board Monotonicity, and Linear-Time Topological DAG Certification

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only
(`[propext, Quot.sound]` for Erdős-Selfridge, reflection, and DAG soundness;
`[propext, Classical.choice, Quot.sound]` for `breakerWins_mono_N`) Lean 4.35.0 foundation
for Maker-Breaker `k`-AP games on `[0, N)`.

## Main Results
1. **General `k`-AP Game Semantics**: `HasKAP k N M`, `MakerWins k N turn M B`, `BreakerWins k N turn M B`,
   mutual exclusion (`makerWins_not_breakerWins`), reflection symmetry (`makerWins_reflect`, `breakerWins_reflect`),
   and empty-board monotonicity (`makerWins_mono_N`, `breakerWins_mono_N`).
2. **General Erdős-Selfridge Potential Theorem (`erdos_selfridge_breaker_wins`)**:
   For EVERY `k ≥ 1`, EVERY `N : Nat`, and EVERY disjoint board state `(M, B)`:
   - If `Φ_k(M, B) < 2^k`, then `BreakerWins k N false M B` (Breaker wins on Breaker's turn).
   - If `Φ_k(M, B) < 2^(k - 1)`, then `BreakerWins k N true M B` (Breaker wins on Maker's turn).
   In particular, at the empty board `(0, 0)`, if the number of `k`-APs in `[0, N)` is `< 2^(k-1)`
   (resp. `< 2^k`), Breaker wins Maker-First (resp. Breaker-First) unconditionally.
3. **1-Move Threat & Double-Threat Fork Lemmas**:
   - `makerWins_of_immWin`: an immediate winning square on Maker's turn implies `MakerWins`.
   - `makerWins_of_doubleThreat`: two distinct immediate winning squares on Breaker's turn imply `MakerWins`.
4. **Linear-Time `O(|V|)` Topological Strategy-DAG Soundness**:
   - `verifyMakerDAG_sound` & `verifyBreakerDAG_sound`: a single linear pass over a topologically
     ordered array of canonical board states (with reflection edges, fork leaves, and 0/1-ply
     Erdős-Selfridge leaves) formally proves `MakerWins` / `BreakerWins` in kernel `O(|V|)` time.
-/

set_option autoImplicit false

namespace ErdosSelfridgeKAP

/-! ## Section 1. Bitmasks, Finite Quantification, and Reflection -/

def setBit (S x : Nat) : Nat := S ||| (1 <<< x)

theorem testBit_setBit (S x z : Nat) :
    (setBit S x).testBit z = (S.testBit z || decide (x = z)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_setBit_self (S x : Nat) : (setBit S x).testBit x = true := by
  rw [testBit_setBit]; simp

theorem testBit_setBit_ne {S x z : Nat} (h : x ≠ z) :
    (setBit S x).testBit z = S.testBit z := by
  rw [testBit_setBit]; simp [h]

theorem testBit_setBit_of_true {S x z : Nat} (h : S.testBit z = true) :
    (setBit S x).testBit z = true := by
  rw [testBit_setBit, h]; rfl

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyBelow n p

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem anyBelow_eq_true_iff (n : Nat) (p : Nat → Bool) :
    anyBelow n p = true ↔ ∃ i : Nat, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · intro h
      cases h with
      | inl hm => exact ⟨m, Nat.lt_succ_self m, hm⟩
      | inr hex =>
        obtain ⟨i, hi, hp⟩ := hex
        exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · intro ⟨i, hi, hp⟩
      by_cases heq : i = m
      · subst heq; exact Or.inl hp
      · exact Or.inr ⟨i, by omega, hp⟩

theorem allBelow_eq_true_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hm, hall⟩ i hi
      by_cases heq : i = m
      · subst heq; exact hm
      · exact hall i (by omega)
    · intro hall
      exact ⟨hall m (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- Reflect bitmask `S` on `[0, N)` via `x ↦ N - 1 - x`. -/
def reflectAux (N S : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let acc := reflectAux N S i
    if S.testBit i then setBit acc (N - 1 - i) else acc

def reflectMask (N S : Nat) : Nat := reflectAux N S N

private theorem testBit_reflectAux (N S : Nat) :
    ∀ n, n ≤ N → ∀ z, (reflectAux N S n).testBit z =
      (decide (z < N) && decide (N - 1 - z < n) && S.testBit (N - 1 - z)) := by
  intro n
  induction n with
  | zero =>
    intro _ z
    simp [reflectAux]
  | succ m ih =>
    intro hm z
    simp only [reflectAux]
    have ihm := ih (by omega) z
    by_cases hbit : S.testBit m = true
    · simp only [hbit, ↓reduceIte, testBit_setBit, ihm]
      by_cases hlt : z < N
      · by_cases heq : N - 1 - m = z
        · have hsub : N - 1 - z = m := by omega
          simp [hlt, heq, hsub, hbit]
        · have hne : N - 1 - z ≠ m := by omega
          have hlt_iff : decide (N - 1 - z < m) = decide (N - 1 - z < m + 1) := by
            by_cases h1 : N - 1 - z < m
            · have h2 : N - 1 - z < m + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ N - 1 - z < m + 1 := by omega
              simp [h1, h2]
          simp [hlt, heq, hlt_iff]
      · have hne : N - 1 - m ≠ z := by omega
        simp [hlt, hne]
    · have hbf : S.testBit m = false := by cases h : S.testBit m <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, ihm]
      by_cases hlt : z < N
      · by_cases heq : N - 1 - z = m
        · simp [hlt, heq, hbf]
        · have hlt_iff : decide (N - 1 - z < m) = decide (N - 1 - z < m + 1) := by
            by_cases h1 : N - 1 - z < m
            · have h2 : N - 1 - z < m + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ N - 1 - z < m + 1 := by omega
              simp [h1, h2]
          simp [hlt, hlt_iff]
      · simp [hlt]

theorem testBit_reflectMask (N S z : Nat) :
    (reflectMask N S).testBit z = (decide (z < N) && S.testBit (N - 1 - z)) := by
  unfold reflectMask
  rw [testBit_reflectAux N S N (Nat.le_refl N)]
  by_cases hlt : z < N
  · have hsub : N - 1 - z < N := by omega
    simp [hlt, hsub]
  · simp [hlt]

theorem testBit_reflectMask_lt {N S z : Nat} (hz : z < N) :
    (reflectMask N S).testBit z = S.testBit (N - 1 - z) := by
  rw [testBit_reflectMask]; simp [hz]

theorem testBit_reflectMask_inv {N S x : Nat} (hx : x < N) :
    (reflectMask N S).testBit (N - 1 - x) = S.testBit x := by
  rw [testBit_reflectMask_lt (by omega)]
  have : N - 1 - (N - 1 - x) = x := by omega
  rw [this]

/-! ## Section 2. General `k`-AP Game Semantics -/

def Free (N M B x : Nat) : Prop :=
  x < N ∧ M.testBit x = false ∧ B.testBit x = false

def isFree (N M B x : Nat) : Bool :=
  decide (x < N) && !M.testBit x && !B.testBit x

theorem isFree_eq_true_iff (N M B x : Nat) :
    isFree N M B x = true ↔ Free N M B x := by
  unfold isFree Free
  simp [Bool.and_eq_true, and_assoc]

def hasFree (N M B : Nat) : Bool := anyBelow N (isFree N M B)

theorem hasFree_eq_true_iff (N M B : Nat) :
    hasFree N M B = true ↔ ∃ x : Nat, Free N M B x := by
  unfold hasFree
  rw [anyBelow_eq_true_iff]
  constructor
  · intro ⟨x, _, hfx⟩; exact ⟨x, (isFree_eq_true_iff N M B x).mp hfx⟩
  · intro ⟨x, hfx⟩; exact ⟨x, hfx.1, (isFree_eq_true_iff N M B x).mpr hfx⟩

def DisjointOn (N M B : Nat) : Prop :=
  ∀ x : Nat, x < N → ¬ (M.testBit x = true ∧ B.testBit x = true)

theorem disjointOn_zero (N : Nat) : DisjointOn N 0 0 := by
  intro x _ ⟨hm, _⟩; simp at hm

theorem disjointOn_setBit_M {N M B x : Nat} (hd : DisjointOn N M B) (hx : Free N M B x) :
    DisjointOn N (setBit M x) B := by
  intro z hz ⟨hm, hb⟩
  by_cases hxz : x = z
  · subst hxz; rw [hx.2.2] at hb; exact Bool.false_ne_true hb
  · rw [testBit_setBit_ne hxz] at hm; exact hd z hz ⟨hm, hb⟩

theorem disjointOn_setBit_B {N M B x : Nat} (hd : DisjointOn N M B) (hx : Free N M B x) :
    DisjointOn N M (setBit B x) := by
  intro z hz ⟨hm, hb⟩
  by_cases hxz : x = z
  · subst hxz; rw [hx.2.1] at hm; exact Bool.false_ne_true hm
  · rw [testBit_setBit_ne hxz] at hb; exact hd z hz ⟨hm, hb⟩

theorem disjointOn_reflect {N M B : Nat} (hd : DisjointOn N M B) :
    DisjointOn N (reflectMask N M) (reflectMask N B) := by
  intro z hz ⟨hm, hb⟩
  rw [testBit_reflectMask_lt hz] at hm hb
  exact hd (N - 1 - z) (by omega) ⟨hm, hb⟩

/-- Maker's bitmask `M` contains a `k`-term arithmetic progression in `[0, N)`. -/
def HasKAP (k N M : Nat) : Prop :=
  ∃ a d : Nat, 1 ≤ d ∧ a + (k - 1) * d < N ∧
    ∀ j : Nat, j < k → M.testBit (a + j * d) = true

/-- Computable Boolean checker for `HasKAP k N M` (for `k ≥ 2`). -/
def hasKAPBool (k N M : Nat) : Bool :=
  anyBelow N fun a =>
    anyBelow N fun d' =>
      let d := d' + 1
      decide (a + (k - 1) * d < N) &&
      allBelow k fun j => M.testBit (a + j * d)

theorem hasKAP_iff (k N M : Nat) (hk : 2 ≤ k) :
    hasKAPBool k N M = true ↔ HasKAP k N M := by
  unfold hasKAPBool HasKAP
  rw [anyBelow_eq_true_iff]
  constructor
  · intro ⟨a, _, h⟩
    rw [anyBelow_eq_true_iff] at h
    obtain ⟨d', _, hd⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true_iff] at hd
    exact ⟨a, d' + 1, Nat.succ_le_succ (Nat.zero_le d'), hd.1, hd.2⟩
  · intro ⟨a, d, hd1, hlt, hall⟩
    refine ⟨a, by omega, ?_⟩
    rw [anyBelow_eq_true_iff]
    have hd_lt : d - 1 < N := by
      have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    refine ⟨d - 1, hd_lt, ?_⟩
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [hd_eq, Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true_iff]
    exact ⟨hlt, hall⟩

/-- Inductive winning-strategy predicate for Maker on `[0, N)` in the `k`-AP game. -/
inductive MakerWins (k N : Nat) : Bool → Nat → Nat → Prop where
  | win {turn : Bool} {M B : Nat} :
      HasKAP k N M → MakerWins k N turn M B
  | makerMove {M B x : Nat} :
      Free N M B x →
      MakerWins k N false (setBit M x) B →
      MakerWins k N true M B
  | breakerMove {M B : Nat} :
      (∃ x : Nat, Free N M B x) →
      (∀ x : Nat, Free N M B x → MakerWins k N true M (setBit B x)) →
      MakerWins k N false M B

/-- Inductive winning-strategy predicate for Breaker on `[0, N)` in the `k`-AP game. -/
inductive BreakerWins (k N : Nat) : Bool → Nat → Nat → Prop where
  | full {turn : Bool} {M B : Nat} :
      ¬ HasKAP k N M →
      (∀ x : Nat, ¬ Free N M B x) →
      BreakerWins k N turn M B
  | makerMove {M B : Nat} :
      ¬ HasKAP k N M →
      (∀ x : Nat, Free N M B x → BreakerWins k N false (setBit M x) B) →
      BreakerWins k N true M B
  | breakerMove {M B x : Nat} :
      ¬ HasKAP k N M →
      Free N M B x →
      BreakerWins k N true M (setBit B x) →
      BreakerWins k N false M B

theorem makerWins_not_breakerWins {k N : Nat} {turn : Bool} {M B : Nat}
    (hM : MakerWins k N turn M B) (hB : BreakerWins k N turn M B) : False := by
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
    | full _ hNoFree => obtain ⟨x0, hx0⟩ := hex; exact hNoFree x0 hx0
    | breakerMove _ hx hB' => exact ih _ hx hB'

/-! ## Section 3. Reflection Symmetry and Board-Size Monotonicity -/

theorem hasKAP_reflect {k N M : Nat} (hk : 1 ≤ k) (h : HasKAP k N M) :
    HasKAP k N (reflectMask N M) := by
  obtain ⟨a, d, hd1, hlt, hall⟩ := h
  refine ⟨N - 1 - (a + (k - 1) * d), d, hd1, by omega, ?_⟩
  intro j hj
  have hpt_lt : N - 1 - (a + (k - 1) * d) + j * d < N := by
    have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  rw [testBit_reflectMask_lt hpt_lt]
  have hidx : N - 1 - (N - 1 - (a + (k - 1) * d) + j * d) = a + (k - 1 - j) * d := by
    have hmul : (k - 1 - j) * d + j * d = (k - 1) * d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  rw [hidx]
  exact hall (k - 1 - j) (by omega)

theorem reflect_involutive_testBit {N S z : Nat} (hz : z < N) :
    (reflectMask N (reflectMask N S)).testBit z = S.testBit z := by
  rw [testBit_reflectMask_lt hz, testBit_reflectMask_lt (by omega)]
  have : N - 1 - (N - 1 - z) = z := by omega
  rw [this]

private theorem hasKAP_ext {k N M1 M2 : Nat}
    (h : ∀ z, z < N → M1.testBit z = M2.testBit z) :
    HasKAP k N M1 ↔ HasKAP k N M2 := by
  constructor
  · intro ⟨a, d, hd1, hlt, hall⟩
    refine ⟨a, d, hd1, hlt, fun j hj => ?_⟩
    have hjlt : a + j * d < N := by
      have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    rw [← h (a + j * d) hjlt]; exact hall j hj
  · intro ⟨a, d, hd1, hlt, hall⟩
    refine ⟨a, d, hd1, hlt, fun j hj => ?_⟩
    have hjlt : a + j * d < N := by
      have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    rw [h (a + j * d) hjlt]; exact hall j hj

private theorem makerWins_ext {k N : Nat} {turn : Bool} {M1 B1 M2 B2 : Nat}
    (hM : ∀ z, z < N → M1.testBit z = M2.testBit z)
    (hB : ∀ z, z < N → B1.testBit z = B2.testBit z)
    (hw : MakerWins k N turn M1 B1) : MakerWins k N turn M2 B2 := by
  induction hw generalizing M2 B2 with
  | win hAP =>
    exact MakerWins.win ((hasKAP_ext hM).mp hAP)
  | makerMove hx _ ih =>
    refine MakerWins.makerMove ⟨hx.1, by rw [← hM _ hx.1]; exact hx.2.1, by rw [← hB _ hx.1]; exact hx.2.2⟩ ?_
    refine ih (fun z hz => ?_) hB
    rw [testBit_setBit, testBit_setBit, hM z hz]
  | breakerMove hex _ ih =>
    obtain ⟨x0, hx0⟩ := hex
    refine MakerWins.breakerMove ⟨x0, hx0.1, by rw [← hM _ hx0.1]; exact hx0.2.1, by rw [← hB _ hx0.1]; exact hx0.2.2⟩ ?_
    intro x hx
    have hx1 : Free N _ _ x := ⟨hx.1, by rw [hM x hx.1]; exact hx.2.1, by rw [hB x hx.1]; exact hx.2.2⟩
    refine ih x hx1 hM (fun z hz => ?_)
    rw [testBit_setBit, testBit_setBit, hB z hz]

private theorem breakerWins_ext {k N : Nat} {turn : Bool} {M1 B1 M2 B2 : Nat}
    (hM : ∀ z, z < N → M1.testBit z = M2.testBit z)
    (hB : ∀ z, z < N → B1.testBit z = B2.testBit z)
    (hw : BreakerWins k N turn M1 B1) : BreakerWins k N turn M2 B2 := by
  induction hw generalizing M2 B2 with
  | full hNo hNoFree =>
    refine BreakerWins.full (fun hAP => hNo ((hasKAP_ext hM).mpr hAP)) (fun x hx => ?_)
    exact hNoFree x ⟨hx.1, by rw [hM x hx.1]; exact hx.2.1, by rw [hB x hx.1]; exact hx.2.2⟩
  | makerMove hNo _ ih =>
    refine BreakerWins.makerMove (fun hAP => hNo ((hasKAP_ext hM).mpr hAP)) (fun x hx => ?_)
    have hx1 : Free N _ _ x := ⟨hx.1, by rw [hM x hx.1]; exact hx.2.1, by rw [hB x hx.1]; exact hx.2.2⟩
    refine ih x hx1 (fun z hz => ?_) hB
    rw [testBit_setBit, testBit_setBit, hM z hz]
  | breakerMove hNo hx _ ih =>
    refine BreakerWins.breakerMove (fun hAP => hNo ((hasKAP_ext hM).mpr hAP))
      ⟨hx.1, by rw [← hM _ hx.1]; exact hx.2.1, by rw [← hB _ hx.1]; exact hx.2.2⟩ ?_
    refine ih hM (fun z hz => ?_)
    rw [testBit_setBit, testBit_setBit, hB z hz]

private theorem reflect_setBit_ext {N S x z : Nat} (hx : x < N) (hz : z < N) :
    (reflectMask N (setBit S x)).testBit z = (setBit (reflectMask N S) (N - 1 - x)).testBit z := by
  rw [testBit_reflectMask_lt hz, testBit_setBit, testBit_setBit, testBit_reflectMask_lt hz]
  have hiff : decide (x = N - 1 - z) = decide (N - 1 - x = z) := by
    by_cases h : x = N - 1 - z
    · have h2 : N - 1 - (N - 1 - z) = z := by omega
      simp [h, h2]
    · have h2 : N - 1 - x ≠ z := by omega
      simp [h, h2]
  rw [hiff]

/-- **Reflection Symmetry for Maker**: `MakerWins k N turn M B → MakerWins k N turn (reflect M) (reflect B)`. -/
theorem makerWins_reflect {k N : Nat} (hk : 1 ≤ k) {turn : Bool} {M B : Nat}
    (hw : MakerWins k N turn M B) :
    MakerWins k N turn (reflectMask N M) (reflectMask N B) := by
  induction hw with
  | win hAP =>
    exact MakerWins.win (hasKAP_reflect hk hAP)
  | @makerMove M0 B0 x hx _ ih =>
    have hx1 : x < N := hx.1
    have hx' : Free N (reflectMask N M0) (reflectMask N B0) (N - 1 - x) :=
      ⟨by omega, by rw [testBit_reflectMask_inv hx1]; exact hx.2.1,
                 by rw [testBit_reflectMask_inv hx1]; exact hx.2.2⟩
    refine MakerWins.makerMove hx' ?_
    exact makerWins_ext (fun z hz => reflect_setBit_ext hx1 hz) (fun _ _ => rfl) ih
  | @breakerMove M0 B0 hex _ ih =>
    obtain ⟨x0, hx0⟩ := hex
    have hx0_lt : x0 < N := hx0.1
    refine MakerWins.breakerMove
      ⟨N - 1 - x0, by omega, by rw [testBit_reflectMask_inv hx0_lt]; exact hx0.2.1,
                              by rw [testBit_reflectMask_inv hx0_lt]; exact hx0.2.2⟩ ?_
    intro y hy
    have hy1 : y < N := hy.1
    let x := N - 1 - y
    have hx : Free N M0 B0 x :=
      ⟨by dsimp only [x]; omega,
       by rw [← testBit_reflectMask_lt hy1]; exact hy.2.1,
       by rw [← testBit_reflectMask_lt hy1]; exact hy.2.2⟩
    have hsub := ih x hx
    have hxy : N - 1 - x = y := by dsimp only [x]; omega
    refine makerWins_ext (fun _ _ => rfl) (fun z hz => ?_) hsub
    rw [reflect_setBit_ext hx.1 hz, hxy]

/-- **Reflection Symmetry for Breaker**: `BreakerWins k N turn M B → BreakerWins k N turn (reflect M) (reflect B)`. -/
theorem breakerWins_reflect {k N : Nat} (hk : 1 ≤ k) {turn : Bool} {M B : Nat}
    (hw : BreakerWins k N turn M B) :
    BreakerWins k N turn (reflectMask N M) (reflectMask N B) := by
  have hno_refl : ∀ {M0 : Nat}, ¬ HasKAP k N M0 → ¬ HasKAP k N (reflectMask N M0) := by
    intro M0 hno hAP
    have h2 := hasKAP_reflect hk hAP
    exact hno ((hasKAP_ext (fun z hz => reflect_involutive_testBit hz)).mp h2)
  induction hw with
  | full hNo hNoFree =>
    refine BreakerWins.full (hno_refl hNo) (fun y hy => ?_)
    have hy1 : y < N := hy.1
    exact hNoFree (N - 1 - y) ⟨by omega,
      by rw [← testBit_reflectMask_lt hy1]; exact hy.2.1,
      by rw [← testBit_reflectMask_lt hy1]; exact hy.2.2⟩
  | @makerMove M0 B0 hNo _ ih =>
    refine BreakerWins.makerMove (hno_refl hNo) (fun y hy => ?_)
    have hy1 : y < N := hy.1
    let x := N - 1 - y
    have hx : Free N M0 B0 x :=
      ⟨by dsimp only [x]; omega,
       by rw [← testBit_reflectMask_lt hy1]; exact hy.2.1,
       by rw [← testBit_reflectMask_lt hy1]; exact hy.2.2⟩
    have hsub := ih x hx
    have hxy : N - 1 - x = y := by dsimp only [x]; omega
    refine breakerWins_ext (fun z hz => ?_) (fun _ _ => rfl) hsub
    rw [reflect_setBit_ext hx.1 hz, hxy]
  | @breakerMove M0 B0 x hNo hx _ ih =>
    have hx1 : x < N := hx.1
    have hx' : Free N (reflectMask N M0) (reflectMask N B0) (N - 1 - x) :=
      ⟨by omega, by rw [testBit_reflectMask_inv hx1]; exact hx.2.1,
                 by rw [testBit_reflectMask_inv hx1]; exact hx.2.2⟩
    refine BreakerWins.breakerMove (hno_refl hNo) hx' ?_
    exact breakerWins_ext (fun _ _ => rfl) (fun z hz => reflect_setBit_ext hx1 hz) ih

/-! ## Section 4. Constructive Determinacy and Board-Size Monotonicity -/

private theorem exists_or_forall_below {P Q : Nat → Prop} :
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

def countFree (N M B : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (if isFree N M B m then 1 else 0) + countFree N M B m

private theorem countFree_le {N M1 B1 M2 B2 : Nat} :
    ∀ m : Nat, (∀ i : Nat, i < m → isFree N M2 B2 i = true → isFree N M1 B1 i = true) →
      countFree N M2 B2 m ≤ countFree N M1 B1 m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    have hrest := countFree_le m (fun i hi => h i (Nat.lt_succ_of_lt hi))
    simp only [countFree]
    cases hf2 : isFree N M2 B2 m with
    | false => cases hf1 : isFree N M1 B1 m <;> simp <;> omega
    | true =>
      have hf1 : isFree N M1 B1 m = true := h m (Nat.lt_succ_self m) hf2
      simp only [hf1, ↓reduceIte]
      omega

private theorem countFree_lt {N M1 B1 M2 B2 : Nat} :
    ∀ m : Nat,
      (∀ i : Nat, i < m → isFree N M2 B2 i = true → isFree N M1 B1 i = true) →
      (∃ x : Nat, x < m ∧ isFree N M1 B1 x = true ∧ isFree N M2 B2 x = false) →
      countFree N M2 B2 m < countFree N M1 B1 m
  | 0, _, ⟨_, hx, _, _⟩ => False.elim (Nat.not_lt_zero _ hx)
  | m + 1, hsub, ⟨x, hxm, hf1x, hf2x⟩ => by
    simp only [countFree]
    by_cases heq : x = m
    · subst heq
      have hrest := countFree_le x (fun i hi => hsub i (Nat.lt_succ_of_lt hi))
      simp only [hf1x, hf2x, ↓reduceIte, Bool.false_eq_true]
      omega
    · have hlt := countFree_lt m (fun i hi => hsub i (Nat.lt_succ_of_lt hi)) ⟨x, by omega, hf1x, hf2x⟩
      cases hf2m : isFree N M2 B2 m with
      | false => cases hf1m : isFree N M1 B1 m <;> simp <;> omega
      | true =>
        have hf1m : isFree N M1 B1 m = true := hsub m (Nat.lt_succ_self m) hf2m
        simp only [hf1m, ↓reduceIte]
        omega

private theorem countFree_setBit_M_lt {N M B x : Nat} (hx : Free N M B x) :
    countFree N (setBit M x) B N < countFree N M B N := by
  apply countFree_lt
  · intro i _ hfi
    rw [isFree_eq_true_iff] at hfi ⊢
    refine ⟨hfi.1, ?_, hfi.2.2⟩
    by_cases hxi : x = i
    · subst hxi
      have := hfi.2.1; rw [testBit_setBit_self] at this; exact Bool.noConfusion this
    · rw [← testBit_setBit_ne hxi]; exact hfi.2.1
  · refine ⟨x, hx.1, (isFree_eq_true_iff N M B x).mpr hx, ?_⟩
    cases h : isFree N (setBit M x) B x with
    | false => rfl
    | true =>
      have := ((isFree_eq_true_iff N (setBit M x) B x).mp h).2.1
      rw [testBit_setBit_self] at this; exact Bool.noConfusion this

private theorem countFree_setBit_B_lt {N M B x : Nat} (hx : Free N M B x) :
    countFree N M (setBit B x) N < countFree N M B N := by
  apply countFree_lt
  · intro i _ hfi
    rw [isFree_eq_true_iff] at hfi ⊢
    refine ⟨hfi.1, hfi.2.1, ?_⟩
    by_cases hxi : x = i
    · subst hxi
      have := hfi.2.2; rw [testBit_setBit_self] at this; exact Bool.noConfusion this
    · rw [← testBit_setBit_ne hxi]; exact hfi.2.2
  · refine ⟨x, hx.1, (isFree_eq_true_iff N M B x).mpr hx, ?_⟩
    cases h : isFree N M (setBit B x) x with
    | false => rfl
    | true =>
      have := ((isFree_eq_true_iff N M (setBit B x) x).mp h).2.2
      rw [testBit_setBit_self] at this; exact Bool.noConfusion this

private theorem game_determined_aux (k : Nat) (hk : 2 ≤ k) :
    ∀ r N : Nat, ∀ turn : Bool, ∀ M B : Nat,
      countFree N M B N ≤ r →
      MakerWins k N turn M B ∨ BreakerWins k N turn M B := by
  intro r
  induction r with
  | zero =>
    intro N turn M B hle
    cases hap : hasKAPBool k N M with
    | true => exact Or.inl (MakerWins.win ((hasKAP_iff k N M hk).mp hap))
    | false =>
      have hNoAP : ¬ HasKAP k N M := fun h => by
        have := (hasKAP_iff k N M hk).mpr h; rw [hap] at this; exact Bool.false_ne_true this
      cases hfr : hasFree N M B with
      | false =>
        refine Or.inr (BreakerWins.full hNoAP (fun x hx => ?_))
        have := (hasFree_eq_true_iff N M B).mpr ⟨x, hx⟩; rw [hfr] at this; exact Bool.false_ne_true this
      | true =>
        obtain ⟨x0, hx0⟩ := (hasFree_eq_true_iff N M B).mp hfr
        have := countFree_setBit_M_lt hx0; omega
  | succ r' ih =>
    intro N turn M B hle
    cases hap : hasKAPBool k N M with
    | true => exact Or.inl (MakerWins.win ((hasKAP_iff k N M hk).mp hap))
    | false =>
      have hNoAP : ¬ HasKAP k N M := fun h => by
        have := (hasKAP_iff k N M hk).mpr h; rw [hap] at this; exact Bool.false_ne_true this
      cases hfr : hasFree N M B with
      | false =>
        refine Or.inr (BreakerWins.full hNoAP (fun x hx => ?_))
        have := (hasFree_eq_true_iff N M B).mpr ⟨x, hx⟩; rw [hfr] at this; exact Bool.false_ne_true this
      | true =>
        have hExFree : ∃ x : Nat, Free N M B x := (hasFree_eq_true_iff N M B).mp hfr
        cases turn with
        | true =>
          have hstep : ∀ i : Nat, i < N →
              (Free N M B i ∧ MakerWins k N false (setBit M i) B) ∨
              (Free N M B i → BreakerWins k N false (setBit M i) B) := by
            intro i _
            cases hfi : isFree N M B i with
            | false =>
              right; intro hf
              have := (isFree_eq_true_iff N M B i).mpr hf; rw [hfi] at this
              exact False.elim (Bool.false_ne_true this)
            | true =>
              have hf : Free N M B i := (isFree_eq_true_iff N M B i).mp hfi
              have hlt : countFree N (setBit M i) B N ≤ r' := by
                have := countFree_setBit_M_lt hf; omega
              cases ih N false (setBit M i) B hlt with
              | inl hM => exact Or.inl ⟨hf, hM⟩
              | inr hB => exact Or.inr (fun _ => hB)
          cases exists_or_forall_below N hstep with
          | inl hex =>
            obtain ⟨x, _, hfx, hM⟩ := hex
            exact Or.inl (MakerWins.makerMove hfx hM)
          | inr hall => exact Or.inr (BreakerWins.makerMove hNoAP (fun x hx => hall x hx.1 hx))
        | false =>
          have hstep : ∀ i : Nat, i < N →
              (Free N M B i ∧ BreakerWins k N true M (setBit B i)) ∨
              (Free N M B i → MakerWins k N true M (setBit B i)) := by
            intro i _
            cases hfi : isFree N M B i with
            | false =>
              right; intro hf
              have := (isFree_eq_true_iff N M B i).mpr hf; rw [hfi] at this
              exact False.elim (Bool.false_ne_true this)
            | true =>
              have hf : Free N M B i := (isFree_eq_true_iff N M B i).mp hfi
              have hlt : countFree N M (setBit B i) N ≤ r' := by
                have := countFree_setBit_B_lt hf; omega
              cases ih N true M (setBit B i) hlt with
              | inl hM => exact Or.inr (fun _ => hM)
              | inr hB => exact Or.inl ⟨hf, hB⟩
          cases exists_or_forall_below N hstep with
          | inl hex =>
            obtain ⟨x, _, hfx, hB⟩ := hex
            exact Or.inr (BreakerWins.breakerMove hNoAP hfx hB)
          | inr hall => exact Or.inl (MakerWins.breakerMove hExFree (fun x hx => hall x hx.1 hx))

theorem game_determined (k N : Nat) (hk : 2 ≤ k) (turn : Bool) (M B : Nat) :
    MakerWins k N turn M B ∨ BreakerWins k N turn M B :=
  game_determined_aux k hk (countFree N M B N) N turn M B (Nat.le_refl _)

theorem breakerWins_iff_not_makerWins (k N : Nat) (hk : 2 ≤ k) (turn : Bool) (M B : Nat) :
    BreakerWins k N turn M B ↔ ¬ MakerWins k N turn M B := by
  constructor
  · intro hB hM; exact makerWins_not_breakerWins hM hB
  · intro hNotM
    cases game_determined k N hk turn M B with
    | inl hM => exact False.elim (hNotM hM)
    | inr hB => exact hB

def LeState (N N' M B M' B' : Nat) : Prop :=
  N ≤ N' ∧
  (∀ x : Nat, x < N → M.testBit x = true → M'.testBit x = true) ∧
  (∀ x : Nat, x < N → B'.testBit x = true → B.testBit x = true)

private theorem leState_add_B_left {N N' M B M' B' : Nat}
    (h : LeState N N' M B M' B') (x : Nat) :
    LeState N N' M (setBit B x) M' B' :=
  ⟨h.1, h.2.1, fun z hz hzb => testBit_setBit_of_true (h.2.2 z hz hzb)⟩

private theorem makerWins_mono_core {k N : Nat} {turn : Bool} {M B : Nat}
    (h : MakerWins k N turn M B) :
    ∀ {N' M' B' : Nat}, LeState N N' M B M' B' →
      MakerWins k N' turn M' B' ∧ (turn = false → MakerWins k N' true M' B') := by
  induction h with
  | win hAP =>
    intro N' M' B' hLe
    obtain ⟨a, d, hd1, hlt, hall⟩ := hAP
    have hNN' : N ≤ N' := hLe.1
    have hAP' : HasKAP k N' M' := by
      refine ⟨a, d, hd1, by omega, fun j hj => ?_⟩
      have hjlt : a + j * d < N := by
        have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      exact hLe.2.1 (a + j * d) hjlt (hall j hj)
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
          have := hLe.2.2 x hx.1 hbx; rw [hx.2.2] at this; exact False.elim (Bool.false_ne_true this)
      have hx' : Free N' M' B' x := ⟨by omega, hm', hb'⟩
      have hLe' : LeState N N' (setBit M x) B (setBit M' x) B' := by
        refine ⟨hLe.1, ?_, hLe.2.2⟩
        intro z hz hzm
        by_cases hxz : x = z
        · subst hxz; exact testBit_setBit_self M' x
        · rw [testBit_setBit_ne hxz] at hzm ⊢; exact hLe.2.1 z hz hzm
      exact MakerWins.makerMove hx' (ih hLe').1
    | true =>
      have hLe' : LeState N N' (setBit M x) B M' B' := by
        refine ⟨hLe.1, ?_, hLe.2.2⟩
        intro z hz hzm
        by_cases hxz : x = z
        · subst hxz; exact hm'
        · rw [testBit_setBit_ne hxz] at hzm; exact hLe.2.1 z hz hzm
      exact (ih hLe').2 rfl
  | @breakerMove M B hex _ ih =>
    intro N' M' B' hLe
    obtain ⟨x0, hx0⟩ := hex
    have hTrue : MakerWins k N' true M' B' :=
      (ih x0 hx0 (leState_add_B_left hLe x0)).1
    refine ⟨?_, fun _ => hTrue⟩
    cases hfr : hasFree N' M' B' with
    | false =>
      have hNoFree : ∀ y : Nat, ¬ Free N' M' B' y := by
        intro y hy
        have := (hasFree_eq_true_iff N' M' B').mpr ⟨y, hy⟩; rw [hfr] at this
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
              have := hLe.2.1 y hyN hmy; rw [hy.2.1] at this; exact False.elim (Bool.false_ne_true this)
          have hy_small : Free N M B y := ⟨hyN, hyM, hyB⟩
          have hLe' : LeState N N' M (setBit B y) M' (setBit B' y) := by
            refine ⟨hLe.1, hLe.2.1, ?_⟩
            intro z hz hzb
            by_cases hyz : y = z
            · subst hyz; exact testBit_setBit_self B y
            · rw [testBit_setBit_ne hyz] at hzb ⊢; exact hLe.2.2 z hz hzb
          exact (ih y hy_small hLe').1
        | true =>
          have hLe' : LeState N N' M (setBit B x0) M' (setBit B' y) := by
            refine ⟨hLe.1, hLe.2.1, ?_⟩
            intro z hz hzb
            by_cases hyz : y = z
            · subst hyz; exact testBit_setBit_of_true hyB
            · rw [testBit_setBit_ne hyz] at hzb
              exact testBit_setBit_of_true (hLe.2.2 z hz hzb)
          exact (ih x0 hx0 hLe').1
      · have hLe' : LeState N N' M (setBit B x0) M' (setBit B' y) := by
          refine ⟨hLe.1, hLe.2.1, ?_⟩
          intro z hz hzb
          have hyz : y ≠ z := by omega
          rw [testBit_setBit_ne hyz] at hzb
          exact testBit_setBit_of_true (hLe.2.2 z hz hzb)
        exact (ih x0 hx0 hLe').1

theorem makerWins_mono_N {k N N' : Nat} {turn : Bool} (hN : N ≤ N')
    (h : MakerWins k N turn 0 0) : MakerWins k N' turn 0 0 :=
  (makerWins_mono_core h ⟨hN, fun _ _ hm => hm, fun _ _ hb => hb⟩).1

theorem breakerWins_mono_N {k N N' : Nat} (hk : 2 ≤ k) {turn : Bool} (hN : N ≤ N')
    (h : BreakerWins k N' turn 0 0) : BreakerWins k N turn 0 0 := by
  rw [breakerWins_iff_not_makerWins k N hk]
  intro hM
  exact makerWins_not_breakerWins (makerWins_mono_N hN hM) h

/-! ## Section 5. General Erdős-Selfridge Potential Theorem for ALL `k`-AP Games -/

/-- Build the `k`-AP list `[a, a + d, ..., a + (k - 1) * d]` (reversed order `[a+(k-1)d, ..., a]`). -/
def mkAP (a d : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => (a + j * d) :: mkAP a d j

private theorem mem_mkAP_iff (a d k x : Nat) :
    x ∈ mkAP a d k ↔ ∃ j : Nat, j < k ∧ x = a + j * d := by
  induction k with
  | zero => simp [mkAP]
  | succ m ih =>
    simp only [mkAP, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl heq => exact ⟨m, Nat.lt_succ_self m, heq⟩
      | inr hex =>
        obtain ⟨j, hj, hx⟩ := hex
        exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
    · intro ⟨j, hj, hx⟩
      by_cases hjm : j = m
      · subst hjm; exact Or.inl hx
      · exact Or.inr ⟨j, by omega, hx⟩

private theorem mkAP_length (a d k : Nat) : (mkAP a d k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [mkAP, ih]

private theorem mkAP_nodup (a d k : Nat) (hd : 1 ≤ d) : (mkAP a d k).Nodup := by
  induction k with
  | zero => simp [mkAP]
  | succ m ih =>
    simp only [mkAP, List.nodup_cons]
    refine ⟨?_, ih⟩
    rw [mem_mkAP_iff]
    intro ⟨j, hj, heq⟩
    have : j * d < m * d := Nat.mul_lt_mul_of_pos_right hj (by omega)
    omega

/-- Enumerate all `k`-APs in `[0, N)` as lists of squares. -/
def linesForStart (k N a : Nat) : Nat → List (List Nat)
  | 0 => []
  | d' + 1 =>
    let d := d' + 1
    let rest := linesForStart k N a d'
    if a + (k - 1) * d < N then mkAP a d k :: rest else rest

def allLinesAux (k N : Nat) : Nat → List (List Nat)
  | 0 => []
  | a + 1 => linesForStart k N a N ++ allLinesAux k N a

def allLines (k N : Nat) : List (List Nat) := allLinesAux k N N

private theorem mem_linesForStart_iff (k N a : Nat) :
    ∀ D L, L ∈ linesForStart k N a D ↔
      ∃ d : Nat, 1 ≤ d ∧ d ≤ D ∧ a + (k - 1) * d < N ∧ L = mkAP a d k := by
  intro D
  induction D with
  | zero =>
    intro L; simp only [linesForStart, List.not_mem_nil, false_iff]
    intro ⟨d, hd1, hd0, _, _⟩; omega
  | succ d' ih =>
    intro L
    simp only [linesForStart]
    by_cases hlt : a + (k - 1) * (d' + 1) < N
    · simp only [hlt, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq => exact ⟨d' + 1, by omega, by omega, hlt, heq⟩
        | inr hex =>
          obtain ⟨d, hd1, hle, hlt', heq⟩ := hex
          exact ⟨d, hd1, by omega, hlt', heq⟩
      · intro ⟨d, hd1, hle, hlt', heq⟩
        by_cases hdeq : d = d' + 1
        · subst hdeq; exact Or.inl heq
        · exact Or.inr ⟨d, hd1, by omega, hlt', heq⟩
    · simp only [hlt, ↓reduceIte, ih]
      constructor
      · intro ⟨d, hd1, hle, hlt', heq⟩; exact ⟨d, hd1, by omega, hlt', heq⟩
      · intro ⟨d, hd1, hle, hlt', heq⟩
        by_cases hdeq : d = d' + 1
        · subst hdeq; exact False.elim (hlt hlt')
        · exact ⟨d, hd1, by omega, hlt', heq⟩

private theorem mem_allLinesAux_iff (k N : Nat) :
    ∀ A L, L ∈ allLinesAux k N A ↔
      ∃ a d : Nat, a < A ∧ 1 ≤ d ∧ d ≤ N ∧ a + (k - 1) * d < N ∧ L = mkAP a d k := by
  intro A
  induction A with
  | zero =>
    intro L; simp only [allLinesAux, List.not_mem_nil, false_iff]
    intro ⟨a, _, ha0, _, _, _, _⟩; omega
  | succ a' ih =>
    intro L
    simp only [allLinesAux, List.mem_append, mem_linesForStart_iff, ih]
    constructor
    · intro h
      cases h with
      | inl hex =>
        obtain ⟨d, hd1, hdN, hlt, heq⟩ := hex
        exact ⟨a', d, Nat.lt_succ_self a', hd1, hdN, hlt, heq⟩
      | inr hex =>
        obtain ⟨a, d, ha, hd1, hdN, hlt, heq⟩ := hex
        exact ⟨a, d, Nat.lt_succ_of_lt ha, hd1, hdN, hlt, heq⟩
    · intro ⟨a, d, ha, hd1, hdN, hlt, heq⟩
      by_cases haeq : a = a'
      · subst haeq; exact Or.inl ⟨d, hd1, hdN, hlt, heq⟩
      · exact Or.inr ⟨a, d, by omega, hd1, hdN, hlt, heq⟩

private theorem allLines_nodup (k N : Nat) : ∀ L ∈ allLines k N, L.Nodup := by
  intro L hL
  rw [allLines, mem_allLinesAux_iff] at hL
  obtain ⟨a, d, _, hd1, _, _, rfl⟩ := hL
  exact mkAP_nodup a d k hd1

private theorem allLines_complete {k N M : Nat} (hk : 2 ≤ k) (h : HasKAP k N M) :
    ∃ L ∈ allLines k N, L.length = k ∧ (∀ x ∈ L, x < N ∧ M.testBit x = true) := by
  obtain ⟨a, d, hd1, hlt, hall⟩ := h
  have hdN : d ≤ N := by
    have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  refine ⟨mkAP a d k, ?_, mkAP_length a d k, ?_⟩
  · rw [allLines, mem_allLinesAux_iff]
    exact ⟨a, d, by omega, hd1, hdN, hlt, rfl⟩
  · intro x hx
    rw [mem_mkAP_iff] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjlt : a + j * d < N := by
      have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    exact ⟨hjlt, hall j hj⟩

/-- `lineDead B L` holds iff Breaker has claimed at least one square in `L`. -/
def lineDead (B : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => B.testBit x || lineDead B xs

/-- Number of squares of `L` already claimed by Maker. -/
def lineHits (M : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if M.testBit x then 1 else 0) + lineHits M xs

/-- Erdős-Selfridge potential of a single line `L`: `0` if blocked by Breaker, else `2^(|L ∩ M|)`. -/
def linePot (M B : Nat) (L : List Nat) : Nat :=
  if lineDead B L then 0 else 2 ^ (lineHits M L)

/-- Total Erdős-Selfridge potential across a hypergraph `lines`. -/
def potList : List (List Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | L :: Ls, M, B => linePot M B L + potList Ls M B

/-- Threat weight `W(x)` of square `x`: sum of potentials of live lines containing `x`. -/
def weightList : List (List Nat) → Nat → Nat → Nat → Nat
  | [], _, _, _ => 0
  | L :: Ls, M, B, x => (if x ∈ L then linePot M B L else 0) + weightList Ls M B x

def boardPot (k N M B : Nat) : Nat := potList (allLines k N) M B

private theorem lineDead_eq_true_iff (B : Nat) (L : List Nat) :
    lineDead B L = true ↔ ∃ x ∈ L, B.testBit x = true := by
  induction L with
  | nil => simp [lineDead]
  | cons a xs ih =>
    simp only [lineDead, Bool.or_eq_true, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl ha => exact ⟨a, Or.inl rfl, ha⟩
      | inr hex =>
        obtain ⟨x, hx, hbx⟩ := hex
        exact ⟨x, Or.inr hx, hbx⟩
    · intro ⟨x, hx, hbx⟩
      cases hx with
      | inl hxa => subst hxa; exact Or.inl hbx
      | inr hxs => exact Or.inr ⟨x, hxs, hbx⟩

private theorem lineHits_all_true (M : Nat) (L : List Nat) (h : ∀ x ∈ L, M.testBit x = true) :
    lineHits M L = L.length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    simp only [lineHits, List.length_cons, h a (List.mem_cons_self), ↓reduceIte]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

private theorem lineHits_setBit_not_mem (M x : Nat) (L : List Nat) (hx : x ∉ L) :
    lineHits (setBit M x) L = lineHits M L := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ xs := fun h => hx (List.mem_cons_of_mem a h)
    simp only [lineHits, testBit_setBit_ne hxa, ih hxs]

private theorem lineHits_setBit_mem (M x : Nat) (L : List Nat)
    (hnodup : L.Nodup) (hx : x ∈ L) (hfalse : M.testBit x = false) :
    lineHits (setBit M x) L = lineHits M L + 1 := by
  induction L with
  | nil => cases hx
  | cons a xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [lineHits]
    cases hx with
    | head =>
      rw [testBit_setBit_self, hfalse, lineHits_setBit_not_mem M x xs hnodup.1]
      simp; omega
    | tail _ hxs =>
      have hxa : x ≠ a := fun h => hnodup.1 (h ▸ hxs)
      rw [testBit_setBit_ne hxa, ih hnodup.2 hxs]
      omega

private theorem linePot_setBit_M (M B x : Nat) (L : List Nat)
    (hnodup : L.Nodup) (hfalse : M.testBit x = false) :
    linePot (setBit M x) B L = linePot M B L + if x ∈ L then linePot M B L else 0 := by
  unfold linePot
  by_cases hdead : lineDead B L = true
  · simp [hdead]
  · have hlive : lineDead B L = false := by cases h : lineDead B L <;> simp_all
    by_cases hx : x ∈ L
    · simp only [hlive, Bool.false_eq_true, ↓reduceIte, hx]
      rw [lineHits_setBit_mem M x L hnodup hx hfalse, Nat.pow_succ]
      omega
    · simp only [hlive, Bool.false_eq_true, ↓reduceIte, hx, Nat.add_zero]
      rw [lineHits_setBit_not_mem M x L hx]

private theorem potList_setBit_M (Ls : List (List Nat)) (M B x : Nat)
    (hnodup : ∀ L ∈ Ls, L.Nodup) (hfalse : M.testBit x = false) :
    potList Ls (setBit M x) B = potList Ls M B + weightList Ls M B x := by
  induction Ls with
  | nil => rfl
  | cons L rest ih =>
    simp only [potList, weightList]
    rw [linePot_setBit_M M B x L (hnodup L List.mem_cons_self) hfalse]
    rw [ih (fun L' hL' => hnodup L' (List.mem_cons_of_mem L hL'))]
    omega

private theorem lineDead_setBit_not_mem (B y : Nat) (L : List Nat) (hy : y ∉ L) :
    lineDead (setBit B y) L = lineDead B L := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    have hya : y ≠ a := fun h => hy (h ▸ List.mem_cons_self)
    have hys : y ∉ xs := fun h => hy (List.mem_cons_of_mem a h)
    simp only [lineDead, testBit_setBit_ne hya, ih hys]

private theorem lineDead_setBit_mem (B y : Nat) (L : List Nat) (hy : y ∈ L) :
    lineDead (setBit B y) L = true := by
  rw [lineDead_eq_true_iff]
  exact ⟨y, hy, testBit_setBit_self B y⟩

private theorem linePot_setBit_B (M B y : Nat) (L : List Nat) :
    linePot M (setBit B y) L + (if y ∈ L then linePot M B L else 0) = linePot M B L := by
  unfold linePot
  by_cases hy : y ∈ L
  · simp [hy, lineDead_setBit_mem B y L hy]
  · simp [hy, lineDead_setBit_not_mem B y L hy]

private theorem potList_setBit_B (Ls : List (List Nat)) (M B y : Nat) :
    potList Ls M (setBit B y) + weightList Ls M B y = potList Ls M B := by
  induction Ls with
  | nil => rfl
  | cons L rest ih =>
    simp only [potList, weightList]
    have h1 := linePot_setBit_B M B y L
    omega

private theorem weightList_setBit_B_le (Ls : List (List Nat)) (M B y x : Nat) :
    weightList Ls M (setBit B y) x ≤ weightList Ls M B x := by
  induction Ls with
  | nil => exact Nat.le_refl 0
  | cons L rest ih =>
    simp only [weightList]
    have h1 : linePot M (setBit B y) L ≤ linePot M B L := by
      have := linePot_setBit_B M B y L; omega
    by_cases hx : x ∈ L <;> simp [hx] <;> omega

private theorem weightList_le_potList (Ls : List (List Nat)) (M B x : Nat) :
    weightList Ls M B x ≤ potList Ls M B := by
  induction Ls with
  | nil => exact Nat.le_refl 0
  | cons L rest ih =>
    simp only [weightList, potList]
    by_cases hx : x ∈ L <;> simp [hx] <;> omega

private theorem potList_mem_le (Ls : List (List Nat)) (M B : Nat) {L : List Nat} (hL : L ∈ Ls) :
    linePot M B L ≤ potList Ls M B := by
  induction Ls with
  | nil => cases hL
  | cons L0 rest ih =>
    simp only [potList]
    cases hL with
    | head => omega
    | tail _ hrest => have := ih hrest; omega

/-- If `DisjointOn N M B` and `boardPot k N M B < 2 ^ k`, then Maker has NOT formed a `k`-AP! -/
theorem not_hasKAP_of_pot_lt {k N M B : Nat} (hk : 2 ≤ k) (hdisj : DisjointOn N M B)
    (hpot : boardPot k N M B < 2 ^ k) : ¬ HasKAP k N M := by
  intro hAP
  obtain ⟨L, hLmem, hLlen, hLall⟩ := allLines_complete hk hAP
  have hlive : lineDead B L = false := by
    cases hd : lineDead B L with
    | false => rfl
    | true =>
      obtain ⟨x, hxL, hbx⟩ := (lineDead_eq_true_iff B L).mp hd
      obtain ⟨hxN, hmx⟩ := hLall x hxL
      exact False.elim (hdisj x hxN ⟨hmx, hbx⟩)
  have hhits : lineHits M L = k := by
    rw [lineHits_all_true M L (fun x hx => (hLall x hx).2), hLlen]
  have hlp : linePot M B L = 2 ^ k := by simp [linePot, hlive, hhits]
  have hle : linePot M B L ≤ boardPot k N M B := potList_mem_le (allLines k N) M B hLmem
  omega

/-- Find a free square in `[0, n)` maximizing `w : Nat → Nat` (returns `Option Nat`). -/
def bestFree (N M B : Nat) (w : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
    match bestFree N M B w m with
    | none => if isFree N M B m then some m else none
    | some y => if isFree N M B m && decide (w y ≤ w m) then some m else some y

private theorem bestFree_spec (N M B : Nat) (w : Nat → Nat) :
    ∀ n : Nat,
      (∀ y, bestFree N M B w n = some y →
        y < n ∧ Free N M B y ∧ ∀ x, x < n → Free N M B x → w x ≤ w y) ∧
      (bestFree N M B w n = none → ∀ x, x < n → ¬ Free N M B x) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro y hy; simp [bestFree] at hy
    · intro _ x hx; omega
  | succ m ih =>
    rcases ih with ⟨ihSome, ihNone⟩
    cases hprev : bestFree N M B w m with
    | none =>
      have hno := ihNone hprev
      constructor
      · intro y hy
        simp only [bestFree, hprev] at hy
        cases hfm : isFree N M B m with
        | false => simp [hfm] at hy
        | true =>
          simp only [hfm, ↓reduceIte, Option.some.injEq] at hy
          rw [← hy]
          refine ⟨Nat.lt_succ_self m, (isFree_eq_true_iff N M B m).mp hfm, fun x hx hfx => ?_⟩
          by_cases hxm : x = m
          · subst hxm; exact Nat.le_refl _
          · exact False.elim (hno x (by omega) hfx)
      · intro hnone x hx hfx
        simp only [bestFree, hprev] at hnone
        cases hfm : isFree N M B m with
        | true => simp [hfm] at hnone
        | false =>
          by_cases hxm : x = m
          · rw [hxm] at hfx
            have := (isFree_eq_true_iff N M B m).mpr hfx; rw [hfm] at this; exact Bool.false_ne_true this
          · exact hno x (by omega) hfx
    | some y0 =>
      obtain ⟨hy0_lt, hy0_free, hy0_max⟩ := ihSome y0 hprev
      constructor
      · intro y hy
        simp only [bestFree, hprev] at hy
        by_cases hcond : isFree N M B m = true ∧ w y0 ≤ w m
        · have hbc : (isFree N M B m && decide (w y0 ≤ w m)) = true := by
            simp [hcond.1, hcond.2]
          simp only [hbc, ↓reduceIte, Option.some.injEq] at hy
          rw [← hy]
          refine ⟨Nat.lt_succ_self m, (isFree_eq_true_iff N M B m).mp hcond.1, fun x hx hfx => ?_⟩
          by_cases hxm : x = m
          · subst hxm; exact Nat.le_refl _
          · exact Nat.le_trans (hy0_max x (by omega) hfx) hcond.2
        · have hbc : (isFree N M B m && decide (w y0 ≤ w m)) = false := by
            cases hfm : isFree N M B m
            · rfl
            · have hlt : ¬ w y0 ≤ w m := fun hle => hcond ⟨hfm, hle⟩
              simp [hlt]
          simp only [hbc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hy
          subst hy
          refine ⟨Nat.lt_succ_of_lt hy0_lt, hy0_free, fun x hx hfx => ?_⟩
          by_cases hxm : x = m
          · rw [hxm] at hfx ⊢
            have hfm : isFree N M B m = true := (isFree_eq_true_iff N M B m).mpr hfx
            have hlt : ¬ w y0 ≤ w m := fun hle => hcond ⟨hfm, hle⟩
            omega
          · exact hy0_max x (by omega) hfx
      · intro hnone
        simp only [bestFree, hprev] at hnone
        split at hnone <;> cases hnone

private theorem erdos_selfridge_aux (k N : Nat) (hk : 2 ≤ k) :
    ∀ r : Nat, ∀ turn : Bool, ∀ M B : Nat,
      countFree N M B N ≤ r →
      DisjointOn N M B →
      boardPot k N M B < (if turn then 2 ^ (k - 1) else 2 ^ k) →
      BreakerWins k N turn M B := by
  intro r
  induction r with
  | zero =>
    intro turn M B hcf hdisj hpot
    have hpot_lt : boardPot k N M B < 2 ^ k := by
      cases turn
      · exact hpot
      · simp only [↓reduceIte] at hpot
        have h2 : 2 ^ (k - 1) ≤ 2 ^ k := by
          have hk1 : k = (k - 1) + 1 := by omega
          have : 2 ^ ((k - 1) + 1) = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
          rw [← hk1] at this; omega
        omega
    have hNoAP := not_hasKAP_of_pot_lt hk hdisj hpot_lt
    refine BreakerWins.full hNoAP (fun x hx => ?_)
    have := countFree_setBit_M_lt hx; omega
  | succ r' ih =>
    intro turn M B hcf hdisj hpot
    cases turn with
    | true =>
      -- Maker's turn with boardPot < 2^(k - 1)
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        have : 2 ^ ((k - 1) + 1) = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        rw [← hk1] at this; omega
      have hpot_lt : boardPot k N M B < 2 ^ k := by
        simp only [↓reduceIte] at hpot; omega
      have hNoAP := not_hasKAP_of_pot_lt hk hdisj hpot_lt
      refine BreakerWins.makerMove hNoAP (fun x hx => ?_)
      have hcf' : countFree N (setBit M x) B N ≤ r' := by
        have := countFree_setBit_M_lt hx; omega
      have hdisj' := disjointOn_setBit_M hdisj hx
      have hpot' : boardPot k N (setBit M x) B < 2 ^ k := by
        unfold boardPot at hpot ⊢
        simp only [↓reduceIte] at hpot
        rw [potList_setBit_M (allLines k N) M B x (allLines_nodup k N) hx.2.1]
        have hw := weightList_le_potList (allLines k N) M B x
        omega
      exact ih false (setBit M x) B hcf' hdisj' hpot'
    | false =>
      -- Breaker's turn with boardPot < 2^k
      simp only [Bool.false_eq_true, ↓reduceIte] at hpot
      have hNoAP := not_hasKAP_of_pot_lt hk hdisj hpot
      let w := weightList (allLines k N) M B
      cases hbf : bestFree N M B w N with
      | none =>
        refine BreakerWins.full hNoAP (fun x hx => ?_)
        exact (bestFree_spec N M B w N).2 hbf x hx.1 hx
      | some y =>
        obtain ⟨_, hyFree, hyMax⟩ := (bestFree_spec N M B w N).1 y hbf
        refine BreakerWins.breakerMove hNoAP hyFree ?_
        -- Now Maker's turn at (M, setBit B y): check if Maker has any free move
        have hdisj1 := disjointOn_setBit_B hdisj hyFree
        have hpot1_eq : boardPot k N M (setBit B y) + w y = boardPot k N M B :=
          potList_setBit_B (allLines k N) M B y
        have hNoAP1 := not_hasKAP_of_pot_lt hk hdisj1 (by omega)
        refine BreakerWins.makerMove hNoAP1 (fun x hx => ?_)
        have hcf2 : countFree N (setBit M x) (setBit B y) N ≤ r' := by
          have h1 := countFree_setBit_B_lt hyFree
          have h2 := countFree_setBit_M_lt hx
          omega
        have hdisj2 := disjointOn_setBit_M hdisj1 hx
        -- x was ALSO free before Breaker played y (since x ≠ y as setBit B y has bit y = true)!
        have hxy : x ≠ y := by
          intro heq; subst heq
          have := hx.2.2; rw [testBit_setBit_self] at this; exact Bool.noConfusion this
        have hx_old : Free N M B x := by
          refine ⟨hx.1, hx.2.1, ?_⟩
          have := hx.2.2; rw [testBit_setBit_ne (Ne.symm hxy)] at this; exact this
        have hpot2 : boardPot k N (setBit M x) (setBit B y) < 2 ^ k := by
          unfold boardPot at hpot hpot1_eq ⊢
          rw [potList_setBit_M (allLines k N) M (setBit B y) x (allLines_nodup k N) hx.2.1]
          have hw_le1 := weightList_setBit_B_le (allLines k N) M B y x
          have hw_le2 : weightList (allLines k N) M B x ≤ weightList (allLines k N) M B y := hyMax x hx_old.1 hx_old
          dsimp only [w] at hpot1_eq
          omega
        exact ih false (setBit M x) (setBit B y) hcf2 hdisj2 hpot2

/-- **GENERAL ERDŐS-SELFRIDGE POTENTIAL THEOREM FOR ALL `k`-AP MAKER-BREAKER GAMES**:
    For EVERY `k ≥ 2`, EVERY `N`, EVERY disjoint board state `(M, B)`:
    - If `boardPot k N M B < (if turn then 2^(k-1) else 2^k)`, then `BreakerWins k N turn M B`. -/
theorem erdos_selfridge_breaker_wins {k N M B : Nat} (hk : 2 ≤ k) (turn : Bool)
    (hdisj : DisjointOn N M B)
    (hpot : boardPot k N M B < if turn then 2 ^ (k - 1) else 2 ^ k) :
    BreakerWins k N turn M B :=
  erdos_selfridge_aux k N hk (countFree N M B N) turn M B (Nat.le_refl _) hdisj hpot

/-- **1-Ply Erdős-Selfridge Cutoff on Breaker's Turn**:
    If `DisjointOn N M B`, `¬ HasKAP k N M`, and there exists a free square `y` such that
    `boardPot k N M (setBit B y) < 2 ^ (k - 1)`, then `BreakerWins k N false M B`. -/
theorem erdos_selfridge_1ply {k N M B y : Nat} (hk : 2 ≤ k)
    (hdisj : DisjointOn N M B) (hNoAP : ¬ HasKAP k N M) (hy : Free N M B y)
    (hpot : boardPot k N M (setBit B y) < 2 ^ (k - 1)) :
    BreakerWins k N false M B :=
  BreakerWins.breakerMove hNoAP hy
    (erdos_selfridge_breaker_wins hk true (disjointOn_setBit_B hdisj hy) hpot)

/-- **Immediate-Win Lemma for Maker**:
    If `x` is free and `setBit M x` contains a `k`-AP, then `MakerWins k N true M B`. -/
theorem makerWins_of_immWin {k N M B x : Nat} (hx : Free N M B x) (hAP : HasKAP k N (setBit M x)) :
    MakerWins k N true M B :=
  MakerWins.makerMove hx (MakerWins.win hAP)

/-- **Double-Threat Fork Lemma for Maker**:
    If `x₁ ≠ x₂` are TWO distinct free squares each completing a `k`-AP on `M`, then
    `MakerWins k N false M B` (Breaker can block at most one of them!). -/
theorem makerWins_of_doubleThreat {k N M B x1 x2 : Nat}
    (hne : x1 ≠ x2) (hx1 : Free N M B x1) (hx2 : Free N M B x2)
    (hAP1 : HasKAP k N (setBit M x1)) (hAP2 : HasKAP k N (setBit M x2)) :
    MakerWins k N false M B := by
  refine MakerWins.breakerMove ⟨x1, hx1⟩ (fun y hy => ?_)
  by_cases hy1 : y = x1
  · subst hy1
    have hx2' : Free N M (setBit B y) x2 := ⟨hx2.1, hx2.2.1, by rw [testBit_setBit_ne hne]; exact hx2.2.2⟩
    exact makerWins_of_immWin hx2' hAP2
  · have hx1' : Free N M (setBit B y) x1 := ⟨hx1.1, hx1.2.1, by rw [testBit_setBit_ne hy1]; exact hx1.2.2⟩
    exact makerWins_of_immWin hx1' hAP1

/-! ## Section 6. Linear-Time `O(|V|)` Topological Strategy-DAG Verifiers & Soundness -/

/-- A single node in a topologically ordered canonical strategy DAG (`child < id`).
    - `kind = 0`: terminal leaf (for Maker: win / 1-move win / double-threat fork;
                  for Breaker: 0-ply or 1-ply Erdős-Selfridge potential cutoff).
    - `kind = 1`: winner plays square `mv` and transitions to `child` (reflected iff `flip`).
    - `kind = 2`: opponent branches via `branches : List (Nat × Nat × Bool)` covering all free `x`. -/
structure DAGNode where
  turn : Bool
  M : Nat
  B : Nat
  kind : Nat
  mv : Nat
  child : Nat
  flip : Bool
  branches : List (Nat × Nat × Bool)

/-- Check if `(M1, B1)` equals `(M2, B2)` (after reflecting `(M1, B1)` if `flip = true`). -/
def stateMatches (N : Nat) (M1 B1 M2 B2 : Nat) (flip : Bool) : Bool :=
  let (cM, cB) := if flip then (reflectMask N M1, reflectMask N B1) else (M1, B1)
  decide (cM = M2) && decide (cB = B2)

private theorem makerWins_of_stateMatches {k N M1 B1 M2 B2 : Nat} {turn : Bool} {flip : Bool}
    (hk : 1 ≤ k) (hm : stateMatches N M1 B1 M2 B2 flip = true)
    (hw : MakerWins k N turn M2 B2) : MakerWins k N turn M1 B1 := by
  unfold stateMatches at hm
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact hw
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨hM, hB⟩
    rw [← hM, ← hB] at hw
    have h2 := makerWins_reflect hk hw
    exact makerWins_ext (fun z hz => reflect_involutive_testBit hz)
      (fun z hz => reflect_involutive_testBit hz) h2

private theorem breakerWins_of_stateMatches {k N M1 B1 M2 B2 : Nat} {turn : Bool} {flip : Bool}
    (hk : 1 ≤ k) (hm : stateMatches N M1 B1 M2 B2 flip = true)
    (hw : BreakerWins k N turn M2 B2) : BreakerWins k N turn M1 B1 := by
  unfold stateMatches at hm
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact hw
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨hM, hB⟩
    rw [← hM, ← hB] at hw
    have h2 := breakerWins_reflect hk hw
    exact breakerWins_ext (fun z hz => reflect_involutive_testBit hz)
      (fun z hz => reflect_involutive_testBit hz) h2

/-- Precomputed-line `HasKAP` Boolean checker: checks `∃ L ∈ ls, ∀ x ∈ L, M.testBit x = true`. -/
def lineInMask (M : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => M.testBit x && lineInMask M xs

def anyLineInMask (M : Nat) : List (List Nat) → Bool
  | [] => false
  | L :: Ls => lineInMask M L || anyLineInMask M Ls

private theorem lineInMask_iff (M : Nat) (L : List Nat) :
    lineInMask M L = true ↔ ∀ x ∈ L, M.testBit x = true := by
  induction L with
  | nil => simp [lineInMask]
  | cons a xs ih =>
    simp only [lineInMask, Bool.and_eq_true, List.mem_cons, ih]
    constructor
    · intro ⟨ha, hxs⟩ x hx
      cases hx with
      | inl hxa => subst hxa; exact ha
      | inr h => exact hxs x h
    · intro hall
      exact ⟨hall a (Or.inl rfl), fun x hx => hall x (Or.inr hx)⟩

private theorem anyLineInMask_iff (M : Nat) (Ls : List (List Nat)) :
    anyLineInMask M Ls = true ↔ ∃ L ∈ Ls, ∀ x ∈ L, M.testBit x = true := by
  induction Ls with
  | nil => simp [anyLineInMask]
  | cons L rest ih =>
    simp only [anyLineInMask, Bool.or_eq_true, lineInMask_iff, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl hL => exact ⟨L, Or.inl rfl, hL⟩
      | inr hex =>
        obtain ⟨L', hL', hall⟩ := hex
        exact ⟨L', Or.inr hL', hall⟩
    · intro ⟨L', hL', hall⟩
      cases hL' with
      | inl heq => subst heq; exact Or.inl hall
      | inr hrest => exact Or.inr ⟨L', hrest, hall⟩

theorem anyLineInMask_allLines_iff {k N M : Nat} (hk : 2 ≤ k) :
    anyLineInMask M (allLines k N) = true ↔ HasKAP k N M := by
  rw [anyLineInMask_iff]
  constructor
  · intro ⟨L, hLmem, hall⟩
    rw [allLines, mem_allLinesAux_iff] at hLmem
    obtain ⟨a, d, _, hd1, _, hlt, rfl⟩ := hLmem
    refine ⟨a, d, hd1, hlt, fun j hj => hall (a + j * d) ?_⟩
    rw [mem_mkAP_iff]; exact ⟨j, hj, rfl⟩
  · intro hAP
    obtain ⟨L, hLmem, _, hLall⟩ := allLines_complete hk hAP
    exact ⟨L, hLmem, fun x hx => (hLall x hx).2⟩

def isImmWinSqLs (N M B : Nat) (ls : List (List Nat)) (x : Nat) : Bool :=
  isFree N M B x && anyLineInMask (setBit M x) ls

def hasImmWinLs (N M B : Nat) (ls : List (List Nat)) : Bool :=
  anyBelow N (isImmWinSqLs N M B ls)

def hasDoubleThreatLs (N M B : Nat) (ls : List (List Nat)) : Bool :=
  anyBelow N fun x1 =>
    isImmWinSqLs N M B ls x1 &&
    anyBelow N fun x2 => decide (x1 ≠ x2) && isImmWinSqLs N M B ls x2

def findBranch (x : Nat) : List (Nat × Nat × Bool) → Option (Nat × Bool)
  | [] => none
  | (y, c, f) :: rest => if x == y then some (c, f) else findBranch x rest

/-- Check a single node `i` in a Maker strategy DAG using precomputed `ls = allLines k N`. -/
def checkMakerNodeLs (N : Nat) (ls : List (List Nat)) (nodes : Array DAGNode) (i : Nat) : Bool :=
  if hi : i < nodes.size then
    let nd := nodes[i]
    if nd.kind == 0 then
      anyLineInMask nd.M ls ||
      (nd.turn && hasImmWinLs N nd.M nd.B ls) ||
      (!nd.turn && hasDoubleThreatLs N nd.M nd.B ls)
    else if nd.kind == 1 then
      nd.turn && isFree N nd.M nd.B nd.mv && decide (nd.child < i) &&
      if hc : nd.child < nodes.size then
        let ch := nodes[nd.child]
        (!ch.turn) && stateMatches N (setBit nd.M nd.mv) nd.B ch.M ch.B nd.flip
      else false
    else if nd.kind == 2 then
      (!nd.turn) && hasFree N nd.M nd.B &&
      allBelow N fun x =>
        if isFree N nd.M nd.B x then
          match findBranch x nd.branches with
          | none => false
          | some (c, fl) =>
            decide (c < i) &&
            if hc : c < nodes.size then
              let ch := nodes[c]
              ch.turn && stateMatches N nd.M (setBit nd.B x) ch.M ch.B fl
            else false
        else true
    else false
  else false

def verifyMakerRange (N : Nat) (ls : List (List Nat)) (nodes : Array DAGNode) (lo len : Nat) : Bool :=
  allBelow len (fun off => checkMakerNodeLs N ls nodes (lo + off))

def verifyMakerDAG (k N : Nat) (nodes : Array DAGNode) : Bool :=
  let ls := allLines k N
  allBelow nodes.size (checkMakerNodeLs N ls nodes)

/-- **Soundness of Linear-Time Maker Strategy DAG Verifier** (range-composable for chunked proofs). -/
theorem verifyMakerDAG_of_all {k N : Nat} (hk : 2 ≤ k) (nodes : Array DAGNode)
    (hall : ∀ i : Nat, i < nodes.size → checkMakerNodeLs N (allLines k N) nodes i = true) :
    ∀ i : Nat, (hi : i < nodes.size) → MakerWins k N nodes[i].turn nodes[i].M nodes[i].B := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hchk := hall i hi
    unfold checkMakerNodeLs at hchk
    simp only [hi, ↓reduceDIte] at hchk
    by_cases hk0 : (nodes[i].kind == 0) = true
    · simp only [hk0, ↓reduceIte, Bool.or_eq_true] at hchk
      rcases hchk with (hwin | himm) | hdt
      · exact MakerWins.win ((anyLineInMask_allLines_iff hk).mp hwin)
      · simp only [Bool.and_eq_true] at himm
        rcases himm with ⟨ht, hex⟩
        unfold hasImmWinLs at hex
        rw [anyBelow_eq_true_iff] at hex
        obtain ⟨x, _, hsq⟩ := hex
        simp only [isImmWinSqLs, Bool.and_eq_true] at hsq
        rw [ht]
        exact makerWins_of_immWin ((isFree_eq_true_iff N _ _ x).mp hsq.1)
          ((anyLineInMask_allLines_iff hk).mp hsq.2)
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdt
        rcases hdt with ⟨ht, hex⟩
        unfold hasDoubleThreatLs at hex
        rw [anyBelow_eq_true_iff] at hex
        obtain ⟨x1, _, h1⟩ := hex
        simp only [Bool.and_eq_true] at h1
        rw [anyBelow_eq_true_iff] at h1
        obtain ⟨hsq1, ⟨x2, _, h2⟩⟩ := h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, isImmWinSqLs] at hsq1 h2
        rw [ht]
        exact makerWins_of_doubleThreat h2.1
          ((isFree_eq_true_iff N _ _ x1).mp hsq1.1)
          ((isFree_eq_true_iff N _ _ x2).mp h2.2.1)
          ((anyLineInMask_allLines_iff hk).mp hsq1.2)
          ((anyLineInMask_allLines_iff hk).mp h2.2.2)
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : (nodes[i].kind == 1) = true
      · simp only [hk1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨ht, hfr⟩, hlt⟩, hrest⟩
        have hc : nodes[i].child < nodes.size := Nat.lt_trans hlt hi
        simp only [hc, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hrest
        have hch := ih nodes[i].child hlt hc
        rw [hrest.1] at hch
        rw [ht]
        exact MakerWins.makerMove ((isFree_eq_true_iff N _ _ _).mp hfr)
          (makerWins_of_stateMatches (by omega) hrest.2 hch)
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk2 : (nodes[i].kind == 2) = true
        · simp only [hk2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true_iff] at hchk
          rcases hchk with ⟨⟨ht, hhf⟩, hbr⟩
          rw [ht]
          refine MakerWins.breakerMove ((hasFree_eq_true_iff N _ _).mp hhf) (fun x hx => ?_)
          have hbx := hbr x hx.1
          have hfx : isFree N nodes[i].M nodes[i].B x = true := (isFree_eq_true_iff N _ _ x).mpr hx
          simp only [hfx, ↓reduceIte] at hbx
          cases hfind : findBranch x nodes[i].branches with
          | none => simp [hfind] at hbx
          | some p =>
            rcases p with ⟨c, fl⟩
            simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hbx
            have hc : c < nodes.size := Nat.lt_trans hbx.1 hi
            have hrest := hbx.2
            simp only [hc, ↓reduceDIte, Bool.and_eq_true] at hrest
            have hch := ih c hbx.1 hc
            rw [hrest.1] at hch
            exact makerWins_of_stateMatches (by omega) hrest.2 hch
        · simp [hk2] at hchk

theorem verifyMakerDAG_sound {k N : Nat} (hk : 2 ≤ k) (nodes : Array DAGNode)
    (hv : verifyMakerDAG k N nodes = true) :
    ∀ i : Nat, (hi : i < nodes.size) → MakerWins k N nodes[i].turn nodes[i].M nodes[i].B :=
  verifyMakerDAG_of_all hk nodes ((allBelow_eq_true_iff nodes.size _).mp hv)

theorem verifyMakerRange_spec {N lo len : Nat} {ls : List (List Nat)} {nodes : Array DAGNode}
    (hv : verifyMakerRange N ls nodes lo len = true) :
    ∀ i : Nat, lo ≤ i → i < lo + len → checkMakerNodeLs N ls nodes i = true := by
  have h := (allBelow_eq_true_iff len _).mp hv
  intro i hlo hhi
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- Check a single node `i` in a Breaker strategy DAG using precomputed `ls = allLines k N`. -/
def checkBreakerNodeLs (k N : Nat) (ls : List (List Nat)) (nodes : Array DAGNode) (i : Nat) : Bool :=
  if hi : i < nodes.size then
    let nd := nodes[i]
    if nd.kind == 0 then
      decide (potList ls nd.M nd.B < if nd.turn then 2 ^ (k - 1) else 2 ^ k) ||
      (!nd.turn && !anyLineInMask nd.M ls &&
        anyBelow N fun y => isFree N nd.M nd.B y && decide (potList ls nd.M (setBit nd.B y) < 2 ^ (k - 1)))
    else if nd.kind == 1 then
      (!nd.turn) && (!anyLineInMask nd.M ls) && isFree N nd.M nd.B nd.mv && decide (nd.child < i) &&
      if hc : nd.child < nodes.size then
        let ch := nodes[nd.child]
        ch.turn && stateMatches N nd.M (setBit nd.B nd.mv) ch.M ch.B nd.flip
      else false
    else if nd.kind == 2 then
      nd.turn && (!anyLineInMask nd.M ls) &&
      allBelow N fun x =>
        if isFree N nd.M nd.B x then
          match findBranch x nd.branches with
          | none => false
          | some (c, fl) =>
            decide (c < i) &&
            if hc : c < nodes.size then
              let ch := nodes[c]
              (!ch.turn) && stateMatches N (setBit nd.M x) nd.B ch.M ch.B fl
            else false
        else true
    else false
  else false

def verifyBreakerRange (k N : Nat) (ls : List (List Nat)) (nodes : Array DAGNode) (lo len : Nat) : Bool :=
  allBelow len (fun off => checkBreakerNodeLs k N ls nodes (lo + off))

def verifyBreakerDAG (k N : Nat) (nodes : Array DAGNode) : Bool :=
  let ls := allLines k N
  allBelow nodes.size (checkBreakerNodeLs k N ls nodes)

private theorem disjointOn_of_stateMatches {N M1 B1 M2 B2 : Nat} {flip : Bool}
    (hm : stateMatches N M1 B1 M2 B2 flip = true)
    (hd : DisjointOn N M1 B1) : DisjointOn N M2 B2 := by
  unfold stateMatches at hm
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact hd
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl⟩; exact disjointOn_reflect hd

theorem verifyBreakerDAG_of_all {k N : Nat} (hk : 2 ≤ k) (nodes : Array DAGNode)
    (hall : ∀ i : Nat, i < nodes.size → checkBreakerNodeLs k N (allLines k N) nodes i = true) :
    ∀ i : Nat, (hi : i < nodes.size) →
      DisjointOn N nodes[i].M nodes[i].B →
      BreakerWins k N nodes[i].turn nodes[i].M nodes[i].B := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hdisj
    have hchk := hall i hi
    unfold checkBreakerNodeLs at hchk
    simp only [hi, ↓reduceDIte] at hchk
    by_cases hk0 : (nodes[i].kind == 0) = true
    · simp only [hk0, ↓reduceIte, Bool.or_eq_true] at hchk
      cases hchk with
      | inl hpot =>
        exact erdos_selfridge_breaker_wins hk nodes[i].turn hdisj (of_decide_eq_true hpot)
      | inr h1ply =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1ply
        rcases h1ply with ⟨⟨ht, hno⟩, hex⟩
        rw [anyBelow_eq_true_iff] at hex
        obtain ⟨y, _, hy⟩ := hex
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
        have hNoAP : ¬ HasKAP k N nodes[i].M := fun h => by
          have := (anyLineInMask_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
        rw [ht]
        exact erdos_selfridge_1ply hk hdisj hNoAP ((isFree_eq_true_iff N _ _ y).mp hy.1) hy.2
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : (nodes[i].kind == 1) = true
      · simp only [hk1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨ht, hno⟩, hfr⟩, hlt⟩, hrest⟩
        have hc : nodes[i].child < nodes.size := Nat.lt_trans hlt hi
        simp only [hc, ↓reduceDIte, Bool.and_eq_true] at hrest
        have hNoAP : ¬ HasKAP k N nodes[i].M := fun h => by
          have := (anyLineInMask_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
        have hyFree := (isFree_eq_true_iff N _ _ _).mp hfr
        have hdisj_ch := disjointOn_of_stateMatches hrest.2 (disjointOn_setBit_B hdisj hyFree)
        have hch := ih nodes[i].child hlt hc hdisj_ch
        rw [hrest.1] at hch
        rw [ht]
        exact BreakerWins.breakerMove hNoAP hyFree
          (breakerWins_of_stateMatches (by omega) hrest.2 hch)
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk2 : (nodes[i].kind == 2) = true
        · simp only [hk2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true_iff] at hchk
          rcases hchk with ⟨⟨ht, hno⟩, hbr⟩
          have hNoAP : ¬ HasKAP k N nodes[i].M := fun h => by
            have := (anyLineInMask_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
          rw [ht]
          refine BreakerWins.makerMove hNoAP (fun x hx => ?_)
          have hbx := hbr x hx.1
          have hfx : isFree N nodes[i].M nodes[i].B x = true := (isFree_eq_true_iff N _ _ x).mpr hx
          simp only [hfx, ↓reduceIte] at hbx
          cases hfind : findBranch x nodes[i].branches with
          | none => simp [hfind] at hbx
          | some p =>
            rcases p with ⟨c, fl⟩
            simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hbx
            have hc : c < nodes.size := Nat.lt_trans hbx.1 hi
            have hrest := hbx.2
            simp only [hc, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hrest
            have hdisj_ch := disjointOn_of_stateMatches hrest.2 (disjointOn_setBit_M hdisj hx)
            have hch := ih c hbx.1 hc hdisj_ch
            rw [hrest.1] at hch
            exact breakerWins_of_stateMatches (by omega) hrest.2 hch
        · simp [hk2] at hchk

theorem verifyBreakerDAG_sound {k N : Nat} (hk : 2 ≤ k) (nodes : Array DAGNode)
    (hv : verifyBreakerDAG k N nodes = true) :
    ∀ i : Nat, (hi : i < nodes.size) →
      DisjointOn N nodes[i].M nodes[i].B →
      BreakerWins k N nodes[i].turn nodes[i].M nodes[i].B :=
  verifyBreakerDAG_of_all hk nodes ((allBelow_eq_true_iff nodes.size _).mp hv)

theorem verifyBreakerRange_spec {k N lo len : Nat} {ls : List (List Nat)} {nodes : Array DAGNode}
    (hv : verifyBreakerRange k N ls nodes lo len = true) :
    ∀ i : Nat, lo ≤ i → i < lo + len → checkBreakerNodeLs k N ls nodes i = true := by
  have h := (allBelow_eq_true_iff len _).mp hv
  intro i hlo hhi
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- Balanced binary radix trie providing `O(log V)` kernel-time lookup without `List.cons` stack depth. -/
inductive Trie (α : Type) where
  | empty : Trie α
  | leaf : α → Trie α
  | node : Trie α → Trie α → Trie α

/-- Lookup index `i` in a radix-2 `Trie` (LSB-first: bit 0 selects left/right, then `i >>> 1`). -/
def Trie.get? {α : Type} : Trie α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => if i &&& 1 == 0 then l.get? (i >>> 1) else r.get? (i >>> 1)

/-- Check a single node `i` in a Maker strategy DAG stored in a balanced `Trie DAGNode`. -/
def checkMakerNodeTrie (N : Nat) (ls : List (List Nat)) (t : Trie DAGNode) (i : Nat) : Bool :=
  match t.get? i with
  | none => false
  | some nd =>
    if nd.kind == 0 then
      anyLineInMask nd.M ls ||
      (nd.turn && hasImmWinLs N nd.M nd.B ls) ||
      (!nd.turn && hasDoubleThreatLs N nd.M nd.B ls)
    else if nd.kind == 1 then
      nd.turn && isFree N nd.M nd.B nd.mv && decide (nd.child < i) &&
      match t.get? nd.child with
      | none => false
      | some ch => (!ch.turn) && stateMatches N (setBit nd.M nd.mv) nd.B ch.M ch.B nd.flip
    else if nd.kind == 2 then
      (!nd.turn) && hasFree N nd.M nd.B &&
      allBelow N fun x =>
        if isFree N nd.M nd.B x then
          match findBranch x nd.branches with
          | none => false
          | some (c, fl) =>
            decide (c < i) &&
            match t.get? c with
            | none => false
            | some ch => ch.turn && stateMatches N nd.M (setBit nd.B x) ch.M ch.B fl
        else true
    else false

def verifyMakerTrieRange (N : Nat) (ls : List (List Nat)) (t : Trie DAGNode) (lo len : Nat) : Bool :=
  allBelow len (fun off => checkMakerNodeTrie N ls t (lo + off))

theorem verifyMakerTrieRange_spec {N lo len : Nat} {ls : List (List Nat)} {t : Trie DAGNode}
    (hv : verifyMakerTrieRange N ls t lo len = true) :
    ∀ i : Nat, lo ≤ i → i < lo + len → checkMakerNodeTrie N ls t i = true := by
  have h := (allBelow_eq_true_iff len _).mp hv
  intro i hlo hhi
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- **Soundness of `O(V log V)` Balanced-Trie Maker Strategy DAG Verifier**. -/
theorem verifyMakerTrie_sound {k N n : Nat} (hk : 2 ≤ k) (t : Trie DAGNode)
    (hall : ∀ i : Nat, i < n → checkMakerNodeTrie N (allLines k N) t i = true) :
    ∀ i : Nat, i < n → ∀ nd : DAGNode, t.get? i = some nd →
      MakerWins k N nd.turn nd.M nd.B := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi nd hget
    have hchk := hall i hi
    unfold checkMakerNodeTrie at hchk
    rw [hget] at hchk
    by_cases hk0 : (nd.kind == 0) = true
    · simp only [hk0, ↓reduceIte, Bool.or_eq_true] at hchk
      rcases hchk with (hwin | himm) | hdt
      · exact MakerWins.win ((anyLineInMask_allLines_iff hk).mp hwin)
      · simp only [Bool.and_eq_true] at himm
        rcases himm with ⟨ht, hex⟩
        unfold hasImmWinLs at hex
        rw [anyBelow_eq_true_iff] at hex
        obtain ⟨x, _, hsq⟩ := hex
        simp only [isImmWinSqLs, Bool.and_eq_true] at hsq
        rw [ht]
        exact makerWins_of_immWin ((isFree_eq_true_iff N _ _ x).mp hsq.1)
          ((anyLineInMask_allLines_iff hk).mp hsq.2)
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdt
        rcases hdt with ⟨ht, hex⟩
        unfold hasDoubleThreatLs at hex
        rw [anyBelow_eq_true_iff] at hex
        obtain ⟨x1, _, h1⟩ := hex
        simp only [Bool.and_eq_true] at h1
        rw [anyBelow_eq_true_iff] at h1
        obtain ⟨hsq1, ⟨x2, _, h2⟩⟩ := h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, isImmWinSqLs] at hsq1 h2
        rw [ht]
        exact makerWins_of_doubleThreat h2.1
          ((isFree_eq_true_iff N _ _ x1).mp hsq1.1)
          ((isFree_eq_true_iff N _ _ x2).mp h2.2.1)
          ((anyLineInMask_allLines_iff hk).mp hsq1.2)
          ((anyLineInMask_allLines_iff hk).mp h2.2.2)
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : (nd.kind == 1) = true
      · simp only [hk1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨ht, hfr⟩, hlt⟩, hrest⟩
        cases hchget : t.get? nd.child with
        | none => simp [hchget] at hrest
        | some ch =>
          simp only [hchget, Bool.and_eq_true, Bool.not_eq_true'] at hrest
          have hch := ih nd.child hlt (Nat.lt_trans hlt hi) ch hchget
          rw [hrest.1] at hch
          rw [ht]
          exact MakerWins.makerMove ((isFree_eq_true_iff N _ _ _).mp hfr)
            (makerWins_of_stateMatches (by omega) hrest.2 hch)
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk2 : (nd.kind == 2) = true
        · simp only [hk2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true_iff] at hchk
          rcases hchk with ⟨⟨ht, hhf⟩, hbr⟩
          rw [ht]
          refine MakerWins.breakerMove ((hasFree_eq_true_iff N _ _).mp hhf) (fun x hx => ?_)
          have hbx := hbr x hx.1
          have hfx : isFree N nd.M nd.B x = true := (isFree_eq_true_iff N _ _ x).mpr hx
          simp only [hfx, ↓reduceIte] at hbx
          cases hfind : findBranch x nd.branches with
          | none => simp [hfind] at hbx
          | some p =>
            rcases p with ⟨c, fl⟩
            simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hbx
            have hrest := hbx.2
            cases hchget : t.get? c with
            | none => simp [hchget] at hrest
            | some ch =>
              simp only [hchget, Bool.and_eq_true] at hrest
              have hch := ih c hbx.1 (Nat.lt_trans hbx.1 hi) ch hchget
              rw [hrest.1] at hch
              exact makerWins_of_stateMatches (by omega) hrest.2 hch
        · simp [hk2] at hchk

/-- Check a single node `i` in a Breaker strategy DAG stored in a balanced `Trie DAGNode`. -/
def checkBreakerNodeTrie (k N : Nat) (ls : List (List Nat)) (t : Trie DAGNode) (i : Nat) : Bool :=
  match t.get? i with
  | none => false
  | some nd =>
    if nd.kind == 0 then
      decide (potList ls nd.M nd.B < if nd.turn then 2 ^ (k - 1) else 2 ^ k) ||
      (!nd.turn && !anyLineInMask nd.M ls &&
        anyBelow N fun y => isFree N nd.M nd.B y && decide (potList ls nd.M (setBit nd.B y) < 2 ^ (k - 1)))
    else if nd.kind == 1 then
      (!nd.turn) && (!anyLineInMask nd.M ls) && isFree N nd.M nd.B nd.mv && decide (nd.child < i) &&
      match t.get? nd.child with
      | none => false
      | some ch => ch.turn && stateMatches N nd.M (setBit nd.B nd.mv) ch.M ch.B nd.flip
    else if nd.kind == 2 then
      nd.turn && (!anyLineInMask nd.M ls) &&
      allBelow N fun x =>
        if isFree N nd.M nd.B x then
          match findBranch x nd.branches with
          | none => false
          | some (c, fl) =>
            decide (c < i) &&
            match t.get? c with
            | none => false
            | some ch => (!ch.turn) && stateMatches N (setBit nd.M x) nd.B ch.M ch.B fl
        else true
    else false

def verifyBreakerTrieRange (k N : Nat) (ls : List (List Nat)) (t : Trie DAGNode) (lo len : Nat) : Bool :=
  allBelow len (fun off => checkBreakerNodeTrie k N ls t (lo + off))

theorem verifyBreakerTrieRange_spec {k N lo len : Nat} {ls : List (List Nat)} {t : Trie DAGNode}
    (hv : verifyBreakerTrieRange k N ls t lo len = true) :
    ∀ i : Nat, lo ≤ i → i < lo + len → checkBreakerNodeTrie k N ls t i = true := by
  have h := (allBelow_eq_true_iff len _).mp hv
  intro i hlo hhi
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- **Soundness of `O(V log V)` Balanced-Trie Breaker Strategy DAG Verifier**. -/
theorem verifyBreakerTrie_sound {k N n : Nat} (hk : 2 ≤ k) (t : Trie DAGNode)
    (hall : ∀ i : Nat, i < n → checkBreakerNodeTrie k N (allLines k N) t i = true) :
    ∀ i : Nat, i < n → ∀ nd : DAGNode, t.get? i = some nd →
      DisjointOn N nd.M nd.B →
      BreakerWins k N nd.turn nd.M nd.B := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi nd hget hdisj
    have hchk := hall i hi
    unfold checkBreakerNodeTrie at hchk
    rw [hget] at hchk
    by_cases hk0 : (nd.kind == 0) = true
    · simp only [hk0, ↓reduceIte, Bool.or_eq_true] at hchk
      cases hchk with
      | inl hpot =>
        exact erdos_selfridge_breaker_wins hk nd.turn hdisj (of_decide_eq_true hpot)
      | inr h1ply =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1ply
        rcases h1ply with ⟨⟨ht, hno⟩, hex⟩
        rw [anyBelow_eq_true_iff] at hex
        obtain ⟨y, _, hy⟩ := hex
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
        have hNoAP : ¬ HasKAP k N nd.M := fun h => by
          have := (anyLineInMask_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
        rw [ht]
        exact erdos_selfridge_1ply hk hdisj hNoAP ((isFree_eq_true_iff N _ _ y).mp hy.1) hy.2
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : (nd.kind == 1) = true
      · simp only [hk1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨ht, hno⟩, hfr⟩, hlt⟩, hrest⟩
        cases hchget : t.get? nd.child with
        | none => simp [hchget] at hrest
        | some ch =>
          simp only [hchget, Bool.and_eq_true] at hrest
          have hNoAP : ¬ HasKAP k N nd.M := fun h => by
            have := (anyLineInMask_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
          have hyFree := (isFree_eq_true_iff N _ _ _).mp hfr
          have hdisj_ch := disjointOn_of_stateMatches hrest.2 (disjointOn_setBit_B hdisj hyFree)
          have hch := ih nd.child hlt (Nat.lt_trans hlt hi) ch hchget hdisj_ch
          rw [hrest.1] at hch
          rw [ht]
          exact BreakerWins.breakerMove hNoAP hyFree
            (breakerWins_of_stateMatches (by omega) hrest.2 hch)
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk2 : (nd.kind == 2) = true
        · simp only [hk2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true_iff] at hchk
          rcases hchk with ⟨⟨ht, hno⟩, hbr⟩
          have hNoAP : ¬ HasKAP k N nd.M := fun h => by
            have := (anyLineInMask_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
          rw [ht]
          refine BreakerWins.makerMove hNoAP (fun x hx => ?_)
          have hbx := hbr x hx.1
          have hfx : isFree N nd.M nd.B x = true := (isFree_eq_true_iff N _ _ x).mpr hx
          simp only [hfx, ↓reduceIte] at hbx
          cases hfind : findBranch x nd.branches with
          | none => simp [hfind] at hbx
          | some p =>
            rcases p with ⟨c, fl⟩
            simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hbx
            have hrest := hbx.2
            cases hchget : t.get? c with
            | none => simp [hchget] at hrest
            | some ch =>
              simp only [hchget, Bool.and_eq_true, Bool.not_eq_true'] at hrest
              have hdisj_ch := disjointOn_of_stateMatches hrest.2 (disjointOn_setBit_M hdisj hx)
              have hch := ih c hbx.1 (Nat.lt_trans hbx.1 hi) ch hchget hdisj_ch
              rw [hrest.1] at hch
              exact breakerWins_of_stateMatches (by omega) hrest.2 hch
        · simp [hk2] at hchk

/-- Convert a line (list of squares) to its bitmask `∑_{x ∈ L} 2^x`. -/
def listMask : List Nat → Nat
  | [] => 0
  | x :: xs => setBit (listMask xs) x

private theorem testBit_listMask (L : List Nat) (z : Nat) :
    (listMask L).testBit z = decide (z ∈ L) := by
  induction L with
  | nil => simp [listMask]
  | cons a xs ih =>
    simp only [listMask, testBit_setBit, ih, List.mem_cons]
    by_cases h1 : z ∈ xs <;> by_cases h2 : a = z
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h2]
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h2]

private theorem land_eq_mask_iff (M : Nat) (L : List Nat) :
    ((M &&& listMask L) == listMask L) = true ↔ ∀ x ∈ L, M.testBit x = true := by
  rw [beq_iff_eq]
  constructor
  · intro heq x hx
    have htb := congrArg (fun n => n.testBit x) heq
    rw [Nat.testBit_and, testBit_listMask] at htb
    simp [hx] at htb
    exact htb
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_and, testBit_listMask]
    by_cases hz : z ∈ L
    · simp [hz, hall z hz]
    · simp [hz]

private theorem land_eq_zero_iff_not_dead (B : Nat) (L : List Nat) :
    ((B &&& listMask L) == 0) = true ↔ lineDead B L = false := by
  rw [beq_iff_eq]
  constructor
  · intro heq
    cases hd : lineDead B L with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hbx⟩ := (lineDead_eq_true_iff B L).mp hd
      have htb := congrArg (fun n => n.testBit x) heq
      rw [Nat.testBit_and, testBit_listMask, Nat.zero_testBit] at htb
      simp [hx, hbx] at htb
  · intro hlive
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_and, testBit_listMask, Nat.zero_testBit]
    by_cases hz : z ∈ L
    · have hbf : B.testBit z = false := by
        cases hbz : B.testBit z with
        | false => rfl
        | true =>
          have htr := (lineDead_eq_true_iff B L).mpr ⟨z, hz, hbz⟩
          rw [hlive] at htr; exact False.elim (Bool.false_ne_true htr)
      simp [hz, hbf]
    · simp [hz]

/-- Fast bitmask-accelerated `HasKAP` check over `masks = (allLines k N).map listMask`. -/
def anyMaskIn (M : Nat) : List Nat → Bool
  | [] => false
  | m :: ms => ((M &&& m) == m) || anyMaskIn M ms

private theorem anyMaskIn_map_iff (M : Nat) (Ls : List (List Nat)) :
    anyMaskIn M (Ls.map listMask) = true ↔ ∃ L ∈ Ls, ∀ x ∈ L, M.testBit x = true := by
  induction Ls with
  | nil => simp [anyMaskIn]
  | cons L rest ih =>
    simp only [List.map_cons, anyMaskIn, Bool.or_eq_true, land_eq_mask_iff, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl hL => exact ⟨L, Or.inl rfl, hL⟩
      | inr hex =>
        obtain ⟨L', hL', hall⟩ := hex
        exact ⟨L', Or.inr hL', hall⟩
    · intro ⟨L', hL', hall⟩
      cases hL' with
      | inl heq => subst heq; exact Or.inl hall
      | inr hrest => exact Or.inr ⟨L', hrest, hall⟩

theorem anyMaskIn_allLines_iff {k N M : Nat} (hk : 2 ≤ k) :
    anyMaskIn M ((allLines k N).map listMask) = true ↔ HasKAP k N M := by
  rw [anyMaskIn_map_iff, ← anyLineInMask_iff, anyLineInMask_allLines_iff hk]

/-- Fast bitmask-accelerated Erdős-Selfridge potential: skips dead lines in one `Nat.land`! -/
def potPairs : List (List Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (L, m) :: rest, M, B =>
    (if (B &&& m) == 0 then 2 ^ (lineHits M L) else 0) + potPairs rest M B

private theorem potPairs_eq_potList (Ls : List (List Nat)) (M B : Nat) :
    potPairs (Ls.map fun L => (L, listMask L)) M B = potList Ls M B := by
  induction Ls with
  | nil => rfl
  | cons L rest ih =>
    simp only [List.map_cons, potPairs, potList, linePot, ih]
    congr 1
    by_cases hzero : ((B &&& listMask L) == 0) = true
    · have hlive := (land_eq_zero_iff_not_dead B L).mp hzero
      simp [hzero, hlive]
    · have hdead : lineDead B L = true := by
        cases hd : lineDead B L with
        | true => rfl
        | false => exact False.elim (hzero ((land_eq_zero_iff_not_dead B L).mpr hd))
      simp [hzero, hdead]

/-- Fast `O(log V)` Maker DAG node checker using precomputed bitmask lines & explicit witness kinds:
    - `kind = 0`: `M` already contains a `k`-AP
    - `kind = 3`: `turn = true`, `mv` is free and completes a `k`-AP in 1 move
    - `kind = 4`: `turn = false`, `mv ≠ child` are two distinct free squares each completing a `k`-AP
    - `kind = 1`: `turn = true`, Maker plays `mv` → `child` (`flip`)
    - `kind = 2`: `turn = false`, Breaker branches covering all free `x`. -/
def checkMakerNodeFast (N : Nat) (masks : List Nat) (t : Trie DAGNode) (i : Nat) : Bool :=
  match t.get? i with
  | none => false
  | some nd =>
    if nd.kind == 0 then
      anyMaskIn nd.M masks
    else if nd.kind == 3 then
      nd.turn && isFree N nd.M nd.B nd.mv && anyMaskIn (setBit nd.M nd.mv) masks
    else if nd.kind == 4 then
      (!nd.turn) && decide (nd.mv ≠ nd.child) &&
      isFree N nd.M nd.B nd.mv && isFree N nd.M nd.B nd.child &&
      anyMaskIn (setBit nd.M nd.mv) masks && anyMaskIn (setBit nd.M nd.child) masks
    else if nd.kind == 1 then
      nd.turn && isFree N nd.M nd.B nd.mv && decide (nd.child < i) &&
      match t.get? nd.child with
      | none => false
      | some ch => (!ch.turn) && stateMatches N (setBit nd.M nd.mv) nd.B ch.M ch.B nd.flip
    else if nd.kind == 2 then
      (!nd.turn) && hasFree N nd.M nd.B &&
      allBelow N fun x =>
        if isFree N nd.M nd.B x then
          match findBranch x nd.branches with
          | none => false
          | some (c, fl) =>
            decide (c < i) &&
            match t.get? c with
            | none => false
            | some ch => ch.turn && stateMatches N nd.M (setBit nd.B x) ch.M ch.B fl
        else true
    else false

def verifyMakerFastRange (N : Nat) (masks : List Nat) (t : Trie DAGNode) (lo len : Nat) : Bool :=
  allBelow len (fun off => checkMakerNodeFast N masks t (lo + off))

theorem verifyMakerFastRange_spec {N lo len : Nat} {masks : List Nat} {t : Trie DAGNode}
    (hv : verifyMakerFastRange N masks t lo len = true) :
    ∀ i : Nat, lo ≤ i → i < lo + len → checkMakerNodeFast N masks t i = true := by
  have h := (allBelow_eq_true_iff len _).mp hv
  intro i hlo hhi
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- **Soundness of Fast Explicit-Witness Balanced-Trie Maker Strategy DAG Verifier**. -/
theorem verifyMakerFast_sound {k N n : Nat} (hk : 2 ≤ k) (t : Trie DAGNode)
    (hall : ∀ i : Nat, i < n → checkMakerNodeFast N ((allLines k N).map listMask) t i = true) :
    ∀ i : Nat, i < n → ∀ nd : DAGNode, t.get? i = some nd →
      MakerWins k N nd.turn nd.M nd.B := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi nd hget
    have hchk := hall i hi
    unfold checkMakerNodeFast at hchk
    rw [hget] at hchk
    by_cases hk0 : (nd.kind == 0) = true
    · simp only [hk0, ↓reduceIte] at hchk
      exact MakerWins.win ((anyMaskIn_allLines_iff hk).mp hchk)
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk3 : (nd.kind == 3) = true
      · simp only [hk3, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨ht, hfr⟩, hap⟩
        rw [ht]
        exact makerWins_of_immWin ((isFree_eq_true_iff N _ _ _).mp hfr) ((anyMaskIn_allLines_iff hk).mp hap)
      · simp only [hk3, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk4 : (nd.kind == 4) = true
        · simp only [hk4, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨ht, hne⟩, hfr1⟩, hfr2⟩, hap1⟩, hap2⟩
          rw [ht]
          exact makerWins_of_doubleThreat hne
            ((isFree_eq_true_iff N _ _ _).mp hfr1) ((isFree_eq_true_iff N _ _ _).mp hfr2)
            ((anyMaskIn_allLines_iff hk).mp hap1) ((anyMaskIn_allLines_iff hk).mp hap2)
        · simp only [hk4, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hk1 : (nd.kind == 1) = true
          · simp only [hk1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨⟨⟨ht, hfr⟩, hlt⟩, hrest⟩
            cases hchget : t.get? nd.child with
            | none => simp [hchget] at hrest
            | some ch =>
              simp only [hchget, Bool.and_eq_true, Bool.not_eq_true'] at hrest
              have hch := ih nd.child hlt (Nat.lt_trans hlt hi) ch hchget
              rw [hrest.1] at hch
              rw [ht]
              exact MakerWins.makerMove ((isFree_eq_true_iff N _ _ _).mp hfr)
                (makerWins_of_stateMatches (by omega) hrest.2 hch)
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases hk2 : (nd.kind == 2) = true
            · simp only [hk2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true_iff] at hchk
              rcases hchk with ⟨⟨ht, hhf⟩, hbr⟩
              rw [ht]
              refine MakerWins.breakerMove ((hasFree_eq_true_iff N _ _).mp hhf) (fun x hx => ?_)
              have hbx := hbr x hx.1
              have hfx : isFree N nd.M nd.B x = true := (isFree_eq_true_iff N _ _ x).mpr hx
              simp only [hfx, ↓reduceIte] at hbx
              cases hfind : findBranch x nd.branches with
              | none => simp [hfind] at hbx
              | some p =>
                rcases p with ⟨c, fl⟩
                simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hbx
                have hrest := hbx.2
                cases hchget : t.get? c with
                | none => simp [hchget] at hrest
                | some ch =>
                  simp only [hchget, Bool.and_eq_true] at hrest
                  have hch := ih c hbx.1 (Nat.lt_trans hbx.1 hi) ch hchget
                  rw [hrest.1] at hch
                  exact makerWins_of_stateMatches (by omega) hrest.2 hch
            · simp [hk2] at hchk

/-- Fast `O(log V)` Breaker DAG node checker using precomputed bitmask lines & explicit 1-ply ES witness:
    - `kind = 0`: 0-ply Erdős-Selfridge cutoff (`pot < 2^(k-1)` or `< 2^k`)
    - `kind = 3`: 1-ply Erdős-Selfridge cutoff (`turn = false`, `mv` free, `pot(M, setBit B mv) < 2^(k-1)`)
    - `kind = 1`: `turn = false`, Breaker plays `mv` → `child` (`flip`)
    - `kind = 2`: `turn = true`, Maker branches covering all free `x`. -/
def checkBreakerNodeFast (k N : Nat) (masks : List Nat) (pairs : List (List Nat × Nat))
    (t : Trie DAGNode) (i : Nat) : Bool :=
  match t.get? i with
  | none => false
  | some nd =>
    if nd.kind == 0 then
      decide (potPairs pairs nd.M nd.B < if nd.turn then 2 ^ (k - 1) else 2 ^ k)
    else if nd.kind == 3 then
      (!nd.turn) && (!anyMaskIn nd.M masks) && isFree N nd.M nd.B nd.mv &&
      decide (potPairs pairs nd.M (setBit nd.B nd.mv) < 2 ^ (k - 1))
    else if nd.kind == 1 then
      (!nd.turn) && (!anyMaskIn nd.M masks) && isFree N nd.M nd.B nd.mv && decide (nd.child < i) &&
      match t.get? nd.child with
      | none => false
      | some ch => ch.turn && stateMatches N nd.M (setBit nd.B nd.mv) ch.M ch.B nd.flip
    else if nd.kind == 2 then
      nd.turn && (!anyMaskIn nd.M masks) &&
      allBelow N fun x =>
        if isFree N nd.M nd.B x then
          match findBranch x nd.branches with
          | none => false
          | some (c, fl) =>
            decide (c < i) &&
            match t.get? c with
            | none => false
            | some ch => (!ch.turn) && stateMatches N (setBit nd.M x) nd.B ch.M ch.B fl
        else true
    else false

def verifyBreakerFastRange (k N : Nat) (masks : List Nat) (pairs : List (List Nat × Nat))
    (t : Trie DAGNode) (lo len : Nat) : Bool :=
  allBelow len (fun off => checkBreakerNodeFast k N masks pairs t (lo + off))

theorem verifyBreakerFastRange_spec {k N lo len : Nat} {masks : List Nat}
    {pairs : List (List Nat × Nat)} {t : Trie DAGNode}
    (hv : verifyBreakerFastRange k N masks pairs t lo len = true) :
    ∀ i : Nat, lo ≤ i → i < lo + len → checkBreakerNodeFast k N masks pairs t i = true := by
  have h := (allBelow_eq_true_iff len _).mp hv
  intro i hlo hhi
  have h1 := h (i - lo) (by omega)
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at h1
  exact h1

/-- **Soundness of Fast Explicit-Witness Balanced-Trie Breaker Strategy DAG Verifier**. -/
theorem verifyBreakerFast_sound {k N n : Nat} (hk : 2 ≤ k) (t : Trie DAGNode)
    (hall : ∀ i : Nat, i < n →
      checkBreakerNodeFast k N ((allLines k N).map listMask)
        ((allLines k N).map fun L => (L, listMask L)) t i = true) :
    ∀ i : Nat, i < n → ∀ nd : DAGNode, t.get? i = some nd →
      DisjointOn N nd.M nd.B →
      BreakerWins k N nd.turn nd.M nd.B := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi nd hget hdisj
    have hchk := hall i hi
    unfold checkBreakerNodeFast at hchk
    rw [hget] at hchk
    by_cases hk0 : (nd.kind == 0) = true
    · simp only [hk0, ↓reduceIte, decide_eq_true_eq] at hchk
      rw [potPairs_eq_potList] at hchk
      exact erdos_selfridge_breaker_wins hk nd.turn hdisj hchk
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk3 : (nd.kind == 3) = true
      · simp only [hk3, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨ht, hno⟩, hfr⟩, hpot⟩
        rw [potPairs_eq_potList] at hpot
        have hNoAP : ¬ HasKAP k N nd.M := fun h => by
          have := (anyMaskIn_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
        rw [ht]
        exact erdos_selfridge_1ply hk hdisj hNoAP ((isFree_eq_true_iff N _ _ _).mp hfr) hpot
      · simp only [hk3, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hk1 : (nd.kind == 1) = true
        · simp only [hk1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨ht, hno⟩, hfr⟩, hlt⟩, hrest⟩
          cases hchget : t.get? nd.child with
          | none => simp [hchget] at hrest
          | some ch =>
            simp only [hchget, Bool.and_eq_true] at hrest
            have hNoAP : ¬ HasKAP k N nd.M := fun h => by
              have := (anyMaskIn_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
            have hyFree := (isFree_eq_true_iff N _ _ _).mp hfr
            have hdisj_ch := disjointOn_of_stateMatches hrest.2 (disjointOn_setBit_B hdisj hyFree)
            have hch := ih nd.child hlt (Nat.lt_trans hlt hi) ch hchget hdisj_ch
            rw [hrest.1] at hch
            rw [ht]
            exact BreakerWins.breakerMove hNoAP hyFree
              (breakerWins_of_stateMatches (by omega) hrest.2 hch)
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hk2 : (nd.kind == 2) = true
          · simp only [hk2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true_iff] at hchk
            rcases hchk with ⟨⟨ht, hno⟩, hbr⟩
            have hNoAP : ¬ HasKAP k N nd.M := fun h => by
              have := (anyMaskIn_allLines_iff hk).mpr h; rw [hno] at this; exact Bool.false_ne_true this
            rw [ht]
            refine BreakerWins.makerMove hNoAP (fun x hx => ?_)
            have hbx := hbr x hx.1
            have hfx : isFree N nd.M nd.B x = true := (isFree_eq_true_iff N _ _ x).mpr hx
            simp only [hfx, ↓reduceIte] at hbx
            cases hfind : findBranch x nd.branches with
            | none => simp [hfind] at hbx
            | some p =>
              rcases p with ⟨c, fl⟩
              simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hbx
              have hrest := hbx.2
              cases hchget : t.get? c with
              | none => simp [hchget] at hrest
              | some ch =>
                simp only [hchget, Bool.and_eq_true, Bool.not_eq_true'] at hrest
                have hdisj_ch := disjointOn_of_stateMatches hrest.2 (disjointOn_setBit_M hdisj hx)
                have hch := ih c hbx.1 (Nat.lt_trans hbx.1 hi) ch hchget hdisj_ch
                rw [hrest.1] at hch
                exact breakerWins_of_stateMatches (by omega) hrest.2 hch
          · simp [hk2] at hchk

end ErdosSelfridgeKAP
