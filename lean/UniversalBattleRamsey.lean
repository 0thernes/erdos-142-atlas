-- SPDX-License-Identifier: Apache-2.0
import UniversalBattleCertificate

/-!
# UniversalBattle.Ramsey — a cross-area instance: W(2,3) = 9

The Finitary Battle Principle of `UniversalBattle.Certificate` is area
agnostic.  This module demonstrates it on a *different* area of mathematics
than the Erdős #142 extremal family: Ramsey theory / van der Waerden numbers.

Two independent routes are used, exactly as the template prescribes:

  * **Enumeration route.**  `colorings n` enumerates every two-colouring of
    `n` positions; `mem_colorings` proves the enumeration exhaustive;
    `mono3AP_all9` checks all `2^9 = 512` colourings exhaustively and
    `W23` concludes `W(2, 3) = 9`.
  * **Battery route.**  `colouringCode` encodes a colouring as a binary code;
    `ramseyTest` packages "this colouring has no monochromatic
    three-term progression" as a `Test`; `ramsey_certificate` certifies the
    range `[0, 511]` with the *generic* certificate engine, and
    `ramsey_certificate_W23` proves that this certificate entails the
    combinatorial statement.  The independent witness scan finds nothing in
    the same range, by the cross-validation theorem.

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`,
strictly standard Lean 4.35.0 axioms (kernel core only).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UniversalBattle

/-! ### Route 1: exhaustive enumeration -/

/-- **All two-colourings of `n` positions**, most significant bit first. -/
def colorings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      List.map (fun c => false :: c) (colorings n) ++
        List.map (fun c => true :: c) (colorings n)

/-- Every colouring in the enumeration has the expected length. -/
theorem mem_colorings_length {n : Nat} {c : List Bool} (h : c ∈ colorings n) : c.length = n := by
  induction n generalizing c with
  | zero =>
      simp only [colorings, List.mem_cons] at h
      rcases h with h | h
      · subst h
        rfl
      · exact absurd h (by simp)
  | succ n ih =>
      simp only [colorings, List.mem_append] at h
      rcases h with h | h
      · rcases List.mem_map.mp h with ⟨c0, hc0, rfl⟩
        have hlen := ih hc0
        simp at hlen ⊢
        omega
      · rcases List.mem_map.mp h with ⟨c0, hc0, rfl⟩
        have hlen := ih hc0
        simp at hlen ⊢
        omega

/-- **The enumeration is exhaustive.**  Every two-colouring of `n` positions
    occurs in `colorings n`.  This is what licenses an exhaustive search over
    the enumeration. -/
theorem mem_colorings {n : Nat} {c : List Bool} (h : c.length = n) : c ∈ colorings n := by
  induction c generalizing n with
  | nil =>
      have hn : n = 0 := by
        simp at h
        omega
      subst hn
      simp [colorings]
  | cons b c ih =>
      have hn : c.length + 1 = n := by
        simp at h
        omega
      have hc : c ∈ colorings c.length := ih (by simp)
      cases b with
      | false =>
          have hmem : false :: c ∈ colorings (c.length + 1) := by
            simp only [colorings, List.mem_append]
            exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)
          rw [hn] at hmem
          exact hmem
      | true =>
          have hmem : true :: c ∈ colorings (c.length + 1) := by
            simp only [colorings, List.mem_append]
            exact Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)
          rw [hn] at hmem
          exact hmem

/-- Does the colouring `c` contain a monochromatic three-term arithmetic
    progression? -/
def mono3AP (c : List Bool) : Bool :=
  anyBool (fun d =>
      decide (0 < d) && decide (2 * d < c.length) &&
        anyBool (fun a =>
            decide (a + 2 * d < c.length) &&
              (colourAt c a == colourAt c (a + d)) &&
              (colourAt c (a + d) == colourAt c (a + 2 * d)))
          (List.range (c.length - 2 * d)))
    (List.range c.length)

/-- **Every two-colouring of `[9]` has a monochromatic three-term
    progression.**  Proved by exhaustive search over all `2^9 = 512`
    colourings (machine-checked). -/
theorem mono3AP_all9 : List.all (colorings 9) mono3AP = true := by decide

/-- Every two-colouring of `[9]` has a monochromatic three-term progression. -/
theorem W23_upper {c : List Bool} (hc : c.length = 9) : mono3AP c = true := by
  have hmem : c ∈ colorings 9 := mem_colorings hc
  have hall : ∀ x ∈ colorings 9, mono3AP x = true := List.all_eq_true.mp mono3AP_all9
  exact hall c hmem

/-- A two-colouring of `[8]` with no monochromatic three-term progression. -/
def witness8 : List Bool := [true, true, false, false, true, true, false, false]

/-- The witness colouring has no monochromatic three-term progression
    (machine-checked). -/
theorem W23_lower : mono3AP witness8 = false := by rfl

/-- **W(2,3) = 9**: every two-colouring of `[9]` has a monochromatic
    three-term arithmetic progression, and the colouring `witness8` of `[8]`
    does not. -/
theorem W23 :
    (∀ c : List Bool, c.length = 9 → mono3AP c = true) ∧ mono3AP witness8 = false :=
  ⟨fun c hc => W23_upper hc, W23_lower⟩

/-! ### Route 2: the generic battery -/

/-- The two-colouring of `[n]` with binary code `m`: position `j` takes
    the `j`-th bit of `m`. -/
def colouringCode : Nat → Nat → List Bool
  | m, 0 => []
  | m, n + 1 => (m % 2 == 1) :: colouringCode (m / 2) n

/-- **Every two-colouring has a code.**  The encoding is surjective: for any
    Boolean list `c` there is a code `m < 2 ^ c.length` with
    `colouringCode m c.length = c`. -/
theorem colouringCode_surjective :
    ∀ c : List Bool, ∃ m, m < 2 ^ c.length ∧ colouringCode m c.length = c := by
  intro c
  induction c with
  | nil =>
      refine ⟨0, ?_, ?_⟩
      · decide
      · simp [colouringCode]
  | cons b c ih =>
      rcases ih with ⟨m, hm, hcode⟩
      have hlen : (b :: c).length = c.length + 1 := by simp
      have h1 : m * 2 < 2 ^ c.length * 2 := by omega
      have hp : 2 ^ (c.length + 1) = 2 ^ c.length * 2 := Nat.pow_succ 2 c.length
      by_cases hb : b = true
      · refine ⟨2 * m + 1, ?_, ?_⟩
        · rw [hlen, hp]
          omega
        · have hmod : (2 * m + 1) % 2 = 1 := by omega
          have hdiv : (2 * m + 1) / 2 = m := by omega
          simp [colouringCode, hb, hmod, hdiv, hcode]
      · refine ⟨2 * m, ?_, ?_⟩
        · rw [hlen, hp]
          omega
        · have hmod : (2 * m) % 2 = 0 := by omega
          have hdiv : (2 * m) / 2 = m := by omega
          simp [colouringCode, hb, hmod, hdiv, hcode]

/-- The Ramsey test: is the colouring with code `i` free of monochromatic
    three-term progressions? -/
def ramseyTest : Test where
  run := fun i => !(mono3AP (colouringCode i 9))
  holds := fun i => mono3AP (colouringCode i 9) = false
  sound := by
    intro i h
    cases hb : mono3AP (colouringCode i 9) with
    | false => rfl
    | true =>
        have h' : False := by
          rw [hb] at h
          simp at h
        exact h'.elim
  complete := by
    intro i h
    intro hh
    have h' : mono3AP (colouringCode i 9) = true := by
      cases hb : mono3AP (colouringCode i 9) with
      | false =>
          have h'' : False := by
            rw [hb] at h
            simp at h
          exact h''.elim
      | true => rfl
    rw [hh] at h'
    exact absurd h' (by decide)

/-- **The certificate.**  The generic battery certifies the range
    `[0, 511]`, i.e. all `2^9 = 512` two-colourings of `[9]`. -/
theorem ramsey_certificate : certifyBool ramseyTest id 511 = true := by rfl

/-- **Cross-validation.**  The independent witness scan finds no
    counterexample in the same range, by the cross-validation theorem of
    `UniversalBattle.Certificate`. -/
theorem ramsey_no_witness :
    firstCounterexample ramseyTest id 511 = none := by
  rw [← certifyBool_eq_scan]
  exact ramsey_certificate

/-- **The certificate entails the combinatorial statement.**  The certified
    range covers every two-colouring of `[9]`, and the certificate says that
    none of them avoids a monochromatic three-term progression. -/
theorem ramsey_certificate_W23 :
    certifyBool ramseyTest id 511 = true →
      ∀ c : List Bool, c.length = 9 → mono3AP c = true := by
  intro h c hc
  rcases colouringCode_surjective c with ⟨m, hm, hcode⟩
  have h512 : 2 ^ 9 = 512 := by decide
  have hm' : m < 512 := by
    rw [hc] at hm
    rw [h512] at hm
    exact hm
  have hrun : ramseyTest.run (id m) = false := by
    have hcert := certifyBool_true_iff.mp h m
    exact hcert (by omega)
  have hrun' : !(mono3AP (colouringCode m 9)) = false := by
    simpa [ramseyTest, id] using hrun
  have hmono : mono3AP (colouringCode m 9) = true := by
    cases hb : mono3AP (colouringCode m 9) with
    | false =>
        rw [hb] at hrun'
        simp at hrun'
    | true => rfl
  rw [hc] at hcode
  rw [hcode] at hmono
  exact hmono

/-- The certificate and the combinatorial statement, together. -/
theorem W23_certificate :
    certifyBool ramseyTest id 511 = true ∧
      (∀ c : List Bool, c.length = 9 → mono3AP c = true) :=
  ⟨ramsey_certificate, fun c hc => ramsey_certificate_W23 ramsey_certificate c hc⟩

end UniversalBattle
