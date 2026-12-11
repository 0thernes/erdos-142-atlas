-- SPDX-License-Identifier: Apache-2.0

/-!
# UniversalBattle.Certificate — the Finitary Battle Principle

Every battle run in any area of mathematics ends in the same place: a finite
search either produces a counterexample (a refutation) or produces nothing
(a certificate).  This module formalizes that shared skeleton, with no
assumption whatsoever about the area of mathematics involved.

A `Test` packages a decidable predicate together with its Boolean decision
procedure and the two bridge lemmas that make the procedure trustworthy:

  * `Test.sound`    — `run n = true` implies `holds n`;
  * `Test.complete` — `run n = false` implies `¬ holds n`.

With that in place the two searches are pure Boolean recursions:

  * `certifyBool`        — a certificate: `true` iff the range holds no
    counterexample;
  * `firstCounterexample` — a refutation: the least counterexample found.

The two are independent recursions, and they are proved to agree exactly:

  * `certifyBool_true_iff`         — the certificate is sound *and* complete;
  * `firstCounterexample_none_iff` — the refutation search certifies exactly
    the same ranges;
  * `certifyBool_eq_scan`          — the two independent routes agree
    (cross-validation, not a restatement);
  * `certifyBool_mono`             — certification is downward closed: a
    certificate for a range certifies every smaller range;
  * `counterexample_beyond`         — if a range is certified and a later scan
    returns a witness, that witness lies strictly beyond the certified range.

The last statement is the move a battle actually makes: certify a range, then
report where the first counterexample must be.

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`,
strictly standard Lean 4.35.0 axioms (kernel core only).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UniversalBattle

/-- A decidable predicate packaged with its Boolean decision procedure and the
    two bridge lemmas that make that procedure trustworthy.  Packaging the
    decision procedure explicitly (rather than asking the typeclass elaborator
    for it at every call site) keeps the module free of instance-resolution
    ambiguity. -/
structure Test where
  /-- The Boolean decision procedure. -/
  run : Nat → Bool
  /-- The proposition the procedure decides. -/
  holds : Nat → Prop
  /-- Soundness of the procedure. -/
  sound : ∀ n, run n = true → holds n
  /-- Completeness of the procedure. -/
  complete : ∀ n, run n = false → ¬ holds n

/-- Build a `Test` from any decidable predicate. -/
def Test.ofDecidable {P : Nat → Prop} [DecidablePred P] : Test where
  run := fun n => decide (P n)
  holds := P
  sound := by
    intro n h
    by_cases hp : P n
    · exact hp
    · have h' : (decide (P n)) = false := by simpa [hp]
      rw [h'] at h
      exact absurd h (by decide)
  complete := by
    intro n h
    by_cases hp : P n
    · have h' : (decide (P n)) = true := by simpa [hp]
      rw [h'] at h
      exact absurd h (by decide)
    · exact hp

/-- Boolean dichotomy: a value that is not `true` is `false`. -/
theorem bool_eq_false_of_not_eq_true {b : Bool} (h : ¬ (b = true)) : b = false := by
  cases hb : b with
  | false => rfl
  | true => exact absurd hb h

/-- Boolean dichotomy: a value that is not `false` is `true`. -/
theorem bool_eq_true_of_not_eq_false {b : Bool} (h : ¬ (b = false)) : b = true := by
  cases hb : b with
  | false => exact absurd hb h
  | true => rfl


/-- Boolean "any" over a list of naturals.  A local helper: core Lean has no
    `List.any`. -/
def anyBool (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: t => if p x then true else anyBool p t

/-- The colour at position `i` of a Boolean list (default `false`).  A local
    helper: core Lean 4.35 has no `List.getElem?`. -/
def colourAt : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: t, n + 1 => colourAt t n

/-- **Boolean certificate.**  `certifyBool t f N = true` iff no counterexample
    of `t ∘ f` lies in `[0, N]`. -/
def certifyBool (t : Test) (f : Nat → Nat) : Nat → Bool
  | 0 => !(t.run (f 0))
  | N + 1 => (certifyBool t f N) && !(t.run (f (N + 1)))

/-- **Witness scan.**  Returns the least `m ≤ N` with `t.run (f m) = true`,
    if there is one. -/
def firstCounterexample (t : Test) (f : Nat → Nat) : Nat → Option Nat
  | 0 =>
      match t.run (f 0) with
      | true => some 0
      | false => none
  | N + 1 =>
      match firstCounterexample t f N with
      | some m => some m
      | none =>
          match t.run (f (N + 1)) with
          | true => some (N + 1)
          | false => none

/-! ### The Boolean certificate -/

/-- The Boolean certificate is sound and complete on `[0, N]`. -/
theorem certifyBool_true_iff {t : Test} {f : Nat → Nat} {N : Nat} :
    certifyBool t f N = true ↔ ∀ k, k ≤ N → t.run (f k) = false := by
  induction N with
  | zero =>
      constructor
      · intro h k hk
        have hk0 : k = 0 := by omega
        subst hk0
        have h' : !(t.run (f 0)) = true := by simpa [certifyBool] using h
        cases hb : t.run (f 0) with
        | false => rfl
        | true =>
            rw [hb] at h'
            simp at h'
      · intro h
        have hb : t.run (f 0) = false := h 0 (by omega)
        cases hc : t.run (f 0) with
        | false => simp [certifyBool, hc]
        | true =>
            have hnot : ¬ (t.run (f 0) = true) := by
              intro hh
              rw [hb] at hh
              exact absurd hh (by decide)
            exact (absurd hc hnot : False).elim
  | succ N ih =>
      constructor
      · intro h k hk
        have hsplit : certifyBool t f N = true ∧
            !(t.run (f (N + 1))) = true := by
          simpa [certifyBool, Bool.and_eq_true] using h
        have hlast : t.run (f (N + 1)) = false := by
          have h' : !(t.run (f (N + 1))) = true := hsplit.2
          cases hb : t.run (f (N + 1)) with
          | false => rfl
          | true =>
              rw [hb] at h'
              simp at h'
        rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
        · exact (ih.mp hsplit.1) k (by omega)
        · have hk1 : k = N + 1 := by omega
          subst hk1
          exact hlast
      · intro h
        have hN : certifyBool t f N = true := ih.mpr (fun k hk => h k (by omega))
        have hlast : t.run (f (N + 1)) = false := by
          cases hc : t.run (f (N + 1)) with
          | false => rfl
          | true =>
              have hnot : ¬ (t.run (f (N + 1)) = true) := by
                intro hh
                have hfl : t.run (f (N + 1)) = false := h (N + 1) (by omega)
                rw [hfl] at hh
                exact absurd hh (by decide)
              exact (absurd hc hnot : False).elim
        have h' : (certifyBool t f N) && !(t.run (f (N + 1))) = true := by
          simp [hN, hlast]
        simpa [certifyBool] using h'

/-- **The certificate is sound at the level of the proposition.**  A certified
    range contains no counterexample of the packaged predicate. -/
theorem certifyBool_true_no_counterexample {t : Test} {f : Nat → Nat} {N : Nat}
    (h : certifyBool t f N = true) (k : Nat) (hk : k ≤ N) : ¬ t.holds (f k) := by
  have hrun : t.run (f k) = false := (certifyBool_true_iff.mp h) k hk
  exact t.complete (f k) hrun

/-- **The certificate is complete at the level of the proposition.** -/
theorem certifyBool_true_of_no_counterexample {t : Test} {f : Nat → Nat} {N : Nat}
    (h : ∀ k, k ≤ N → ¬ t.holds (f k)) : certifyBool t f N = true := by
  rw [certifyBool_true_iff]
  intro k hk
  cases hc : t.run (f k) with
  | false => rfl
  | true => exact absurd (t.sound (f k) hc) (h k hk)

/-- A counterexample inside the range falsifies the certificate: no false
    certificate can be produced. -/
theorem certifyBool_false_of_counterexample {t : Test} {f : Nat → Nat} {N k : Nat}
    (hk : k ≤ N) (hrun : t.run (f k) = true) : certifyBool t f N = false := by
  cases hb : certifyBool t f N with
  | false => rfl
  | true =>
      have hrun' : t.run (f k) = false := (certifyBool_true_iff.mp hb) k hk
      have hnot : ¬ (t.run (f k) = true) := by
        intro hh
        rw [hrun'] at hh
        exact absurd hh (by decide)
      exact absurd hrun hnot

/-- **Certification is downward closed.**  A certificate for a range certifies
    every smaller range. -/
theorem certifyBool_mono {t : Test} {f : Nat → Nat} {N M : Nat}
    (hM : certifyBool t f M = true) (hNM : N ≤ M) : certifyBool t f N = true := by
  rw [certifyBool_true_iff] at hM
  rw [certifyBool_true_iff]
  intro k hk
  exact hM k (by omega)

/-! ### The witness scan -/

/-- A range with no witness contains no counterexample. -/
theorem firstCounterexample_none {t : Test} {f : Nat → Nat} {N : Nat}
    (h : firstCounterexample t f N = none) : ∀ k, k ≤ N → t.run (f k) = false := by
  induction N with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have h' : (match t.run (f 0) with | true => some 0 | false => none) = none := h
      cases hb : t.run (f 0) with
      | true =>
          have hbad : some 0 = none := by simpa [hb] using h'
          cases hbad
      | false => rfl
  | succ N ih =>
      have h' : (match firstCounterexample t f N with
          | some m => some m
          | none =>
              match t.run (f (N + 1)) with
              | true => some (N + 1)
              | false => none) = none := by
        simpa only [firstCounterexample] using h
      cases hrec : firstCounterexample t f N with
      | some m' =>
          have hbad : some m' = none := by simpa [hrec] using h'
          cases hbad
      | none =>
          have hlast : (match t.run (f (N + 1)) with
              | true => some (N + 1)
              | false => none) = none := by
            simpa [hrec] using h'
          intro k hk
          rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
          · exact ih hrec k (by omega)
          · have hk1 : k = N + 1 := by omega
            subst hk1
            cases hb : t.run (f (N + 1)) with
            | true =>
                have hbad : some (N + 1) = none := by simpa [hb] using hlast
                cases hbad
            | false => rfl

/-- The witness scan finds a genuine counterexample, within the range, and the
    least one there. -/
theorem firstCounterexample_some_sound {t : Test} {f : Nat → Nat} {N m : Nat}
    (h : firstCounterexample t f N = some m) :
    m ≤ N ∧ t.run (f m) = true ∧ ∀ k, k < m → t.run (f k) = false := by
  induction N generalizing m with
  | zero =>
      have h' : (match t.run (f 0) with | true => some 0 | false => none) = some m := h
      cases hb : t.run (f 0) with
      | true =>
          have hsome : some 0 = some m := by simpa [hb] using h'
          have hm : 0 = m := Option.some.inj hsome
          subst hm
          refine ⟨by omega, hb, ?_⟩
          intro k hk
          exact absurd hk (by omega)
      | false =>
          have hnone : none = some m := by simpa [hb] using h'
          cases hnone
  | succ N ih =>
      have h' : (match firstCounterexample t f N with
          | some m => some m
          | none =>
              match t.run (f (N + 1)) with
              | true => some (N + 1)
              | false => none) = some m := by
        simpa only [firstCounterexample] using h
      cases hrec : firstCounterexample t f N with
      | some m' =>
          have hsome : some m' = some m := by simpa [hrec] using h'
          have hm : m' = m := Option.some.inj hsome
          subst hm
          rcases ih hrec with ⟨hle, hrun, hleast⟩
          refine ⟨by omega, hrun, ?_⟩
          intro k hk
          exact hleast k (by omega)
      | none =>
          have hlast : (match t.run (f (N + 1)) with
              | true => some (N + 1)
              | false => none) = some m := by
            simpa [hrec] using h'
          cases hb : t.run (f (N + 1)) with
          | true =>
              have hsome : some (N + 1) = some m := by simpa [hb] using hlast
              have hm : N + 1 = m := Option.some.inj hsome
              subst hm
              refine ⟨by omega, hb, ?_⟩
              intro k hk
              exact firstCounterexample_none hrec k (by omega)
          | false =>
              have hnone : none = some m := by simpa [hb] using hlast
              cases hnone

/-- The witness scan certifies exactly the ranges the Boolean certificate does. -/
theorem firstCounterexample_none_iff {t : Test} {f : Nat → Nat} {N : Nat} :
    firstCounterexample t f N = none ↔ ∀ k, k ≤ N → t.run (f k) = false := by
  constructor
  · exact firstCounterexample_none
  · intro h
    cases hx : firstCounterexample t f N with
    | none => rfl
    | some m =>
        have hm := firstCounterexample_some_sound hx
        have hfl : t.run (f m) = false := h m hm.1
        have hnot : ¬ (t.run (f m) = true) := by
          intro hh
          rw [hfl] at hh
          exact absurd hh (by decide)
        have hbad : False := absurd hm.2.1 hnot
        exact hbad.elim

/-! ### Cross-validation of the two independent routes -/

/-- **The two independent routes agree.**  The Boolean certificate and the
    witness scan are separate recursions; they certify exactly the same
    ranges.  This is the "no trust gap" statement of the Finitary Battle
    Principle: a certificate and a refutation search cannot disagree. -/
theorem certifyBool_eq_scan {t : Test} {f : Nat → Nat} {N : Nat} :
    certifyBool t f N = true ↔ firstCounterexample t f N = none := by
  constructor
  · intro h
    have h1 : ∀ k, k ≤ N → t.run (f k) = false := certifyBool_true_iff.mp h
    exact firstCounterexample_none_iff.mpr h1
  · intro h
    have h1 : ∀ k, k ≤ N → t.run (f k) = false := firstCounterexample_none_iff.mp h
    exact certifyBool_true_iff.mpr h1

/-- A certificate and a refutation cannot both hold. -/
theorem certifyBool_true_ne_some {t : Test} {f : Nat → Nat} {N m : Nat}
    (h : certifyBool t f N = true) (h' : firstCounterexample t f N = some m) : False := by
  have hnone : firstCounterexample t f N = none := certifyBool_eq_scan.mp h
  have hnot : ¬ (firstCounterexample t f N = none) := by
    intro hh
    rw [h'] at hh
    cases hh
  exact absurd hnone hnot

/-- **The first counterexample lies beyond the certified range.**  If a range is
    certified and a later scan returns a witness, that witness is strictly
    beyond the certified range. -/
theorem counterexample_beyond {t : Test} {f : Nat → Nat} {N M m : Nat}
    (hN : certifyBool t f N = true) (hM : firstCounterexample t f M = some m)
    (hNM : N ≤ M) : N < m := by
  have hnone : firstCounterexample t f N = none := certifyBool_eq_scan.mp hN
  have hm := firstCounterexample_some_sound hM
  have hMm : m ≤ M := hm.1
  have hNm : ¬ (m ≤ N) := by
    intro hle
    have hcontra : t.run (f m) = false := firstCounterexample_none hnone m hle
    have hnot : ¬ (t.run (f m) = true) := by
      intro hh
      rw [hcontra] at hh
      exact absurd hh (by decide)
    exact (absurd hm.2.1 hnot : False).elim
  rcases Nat.eq_or_lt_of_le hNM with hEq | hLt
  · exact (hNm (by simpa [hEq] using hMm)).elim
  · omega

end UniversalBattle
