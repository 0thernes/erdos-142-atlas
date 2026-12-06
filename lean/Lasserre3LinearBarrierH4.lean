/-
  Lasserre3LinearBarrierH4.lean — Unconditional All-N Order-3 Lasserre (Degree-6 SoS)
  Linear Blindness Beyond the Pure-Bernoulli r = k - 2 Wall:
      L_3(H_4(N)) ≥ L_3^+(H_4(N)) ≥ N / 17   for EVERY N : Nat!

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.
-/

import Lasserre3H4Basis

set_option autoImplicit false

namespace Lasserre3H4

/-! ## Section 1: Exact `has4APList` Characterizations on Sizes ≤ 6 and 6-Bucket Bound -/

theorem has4APList_iff (U : List Nat) :
    has4APList U = true ↔
    ∃ a d : Nat, 0 < d ∧
      memNat a U = true ∧ memNat (a + d) U = true ∧
      memNat (a + 2 * d) U = true ∧ memNat (a + 3 * d) U = true := by
  constructor
  · exact has4APList_sound
  · rintro ⟨a, d, hd, h0, h1, h2, h3⟩
    have haux : ∀ xs : List Nat, memNat a xs = true → has4APAux U xs = true := by
      intro xs
      induction xs with
      | nil => intro hm; simp [memNat] at hm
      | cons x rest ih =>
        intro hm
        simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
        simp only [has4APAux, Bool.or_eq_true]
        rcases hm with rfl | hm'
        · left
          have hcb : ∀ ys : List Nat, memNat (a + d) ys = true → has4APAux.checkB U a ys = true := by
            intro ys
            induction ys with
            | nil => intro h'; simp [memNat] at h'
            | cons b bs ihb =>
              intro h'
              simp only [memNat, Bool.or_eq_true, beq_iff_eq] at h'
              simp only [has4APAux.checkB]
              rcases h' with rfl | h''
              · have hlt : a < a + d := by omega
                rw [ite_eq_left hlt]
                have e1 : a + d + (a + d - a) = a + 2 * d := by omega
                have e2 : a + d + 2 * (a + d - a) = a + 3 * d := by omega
                rw [e1, e2, h2, h3]; rfl
              · split
                · split
                  · rfl
                  · exact ihb h''
                · exact ihb h''
          exact hcb U h1
        · right; exact ih hm'
    exact haux U h0

theorem has4APList_len_le_3 {U : List Nat} (hlen : U.length ≤ 3) : has4APList U = false := by
  cases h : has4APList U with
  | false => rfl
  | true =>
    obtain ⟨a, d, hd, h0, h1, h2, h3⟩ := has4APList_sound h
    match U with
    | [] => simp [memNat] at h0
    | [x0] =>
      simp only [memNat, Bool.or_false, beq_iff_eq] at h0 h1; omega
    | [x0, x1] =>
      simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h0 h1 h2; omega
    | [x0, x1, x2] =>
      simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h0 h1 h2 h3; omega
    | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem has4APList_len4 {u0 u1 u2 u3 : Nat} (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) :
    has4APList [u0, u1, u2, u3] = is4AP4 u0 u1 u2 u3 := by
  cases h : is4AP4 u0 u1 u2 u3 with
  | true =>
    simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at h
    rw [has4APList_iff]
    refine ⟨u0, u1 - u0, by omega, by simp [memNat], ?_, ?_, ?_⟩
    · have : u0 + (u1 - u0) = u1 := by omega
      rw [this]; simp [memNat]
    · have : u0 + 2 * (u1 - u0) = u2 := by omega
      rw [this]; simp [memNat]
    · have : u0 + 3 * (u1 - u0) = u3 := by omega
      rw [this]; simp [memNat]
  | false =>
    cases h4 : has4APList [u0, u1, u2, u3] with
    | false => rfl
    | true =>
      obtain ⟨a, d, hd, m0, m1, m2, m3⟩ := has4APList_sound h4
      simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m0 m1 m2 m3
      have htrue : is4AP4 u0 u1 u2 u3 = true := by
        simp only [is4AP4, Bool.and_eq_true, beq_iff_eq]
        omega
      rw [htrue] at h; cases h

theorem has4APList_len5 {u0 u1 u2 u3 u4 : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) :
    has4APList [u0, u1, u2, u3, u4] =
      (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4
       || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) := by
  have hiff : has4APList [u0, u1, u2, u3, u4] = true ↔
      (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4
       || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true := by
    rw [has4APList_iff]
    simp only [Bool.or_eq_true, is4AP4, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨a, d, hd, m0, m1, m2, m3⟩
      simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m0 m1 m2 m3
      have hlt3 : a + 3 * d ≤ u4 := by rcases m3 with h | h | h | h | h <;> omega
      have hlt2 : a + 2 * d ≤ u3 := by rcases m2 with h | h | h | h | h <;> omega
      have hlt1 : a + d ≤ u2 := by rcases m1 with h | h | h | h | h <;> omega
      have ha : a = u0 ∨ a = u1 := by rcases m0 with h | h | h | h | h <;> omega
      rcases ha with ha0 | ha1
      · have h1 : a + d = u1 ∨ a + d = u2 := by rcases m1 with h | h | h | h | h <;> omega
        rcases h1 with h1 | h1
        · have h2 : a + 2 * d = u2 ∨ a + 2 * d = u3 := by rcases m2 with h | h | h | h | h <;> omega
          rcases h2 with h2 | h2
          · rcases m3 with h3 | h3 | h3 | h3 | h3
            · omega
            · omega
            · omega
            · right; omega
            · left; right; omega
          · rcases m3 with h3 | h3 | h3 | h3 | h3
            · omega
            · omega
            · omega
            · omega
            · left; left; right; omega
        · have h2 : a + 2 * d = u3 := by rcases m2 with h | h | h | h | h <;> omega
          have h3 : a + 3 * d = u4 := by rcases m3 with h | h | h | h | h <;> omega
          left; left; left; right; omega
      · have h1 : a + d = u2 := by rcases m1 with h | h | h | h | h <;> omega
        have h2 : a + 2 * d = u3 := by rcases m2 with h | h | h | h | h <;> omega
        have h3 : a + 3 * d = u4 := by rcases m3 with h | h | h | h | h <;> omega
        left; left; left; left; omega
    · intro h
      rcases h with (((⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨e1, e2⟩) | ⟨e1, e2⟩) | ⟨e1, e2⟩
      · refine ⟨u1, u2 - u1, by omega, by simp [memNat], ?_, ?_, ?_⟩
        · have : u1 + (u2 - u1) = u2 := by omega
          rw [this]; simp [memNat]
        · have : u1 + 2 * (u2 - u1) = u3 := by omega
          rw [this]; simp [memNat]
        · have : u1 + 3 * (u2 - u1) = u4 := by omega
          rw [this]; simp [memNat]
      · refine ⟨u0, u2 - u0, by omega, by simp [memNat], ?_, ?_, ?_⟩
        · have : u0 + (u2 - u0) = u2 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 2 * (u2 - u0) = u3 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 3 * (u2 - u0) = u4 := by omega
          rw [this]; simp [memNat]
      · refine ⟨u0, u1 - u0, by omega, by simp [memNat], ?_, ?_, ?_⟩
        · have : u0 + (u1 - u0) = u1 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 2 * (u1 - u0) = u3 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 3 * (u1 - u0) = u4 := by omega
          rw [this]; simp [memNat]
      · refine ⟨u0, u1 - u0, by omega, by simp [memNat], ?_, ?_, ?_⟩
        · have : u0 + (u1 - u0) = u1 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 2 * (u1 - u0) = u2 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 3 * (u1 - u0) = u4 := by omega
          rw [this]; simp [memNat]
      · refine ⟨u0, u1 - u0, by omega, by simp [memNat], ?_, ?_, ?_⟩
        · have : u0 + (u1 - u0) = u1 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 2 * (u1 - u0) = u2 := by omega
          rw [this]; simp [memNat]
        · have : u0 + 3 * (u1 - u0) = u3 := by omega
          rw [this]; simp [memNat]
  cases hL : has4APList [u0, u1, u2, u3, u4] <;>
  cases hR : (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4
       || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) <;> simp_all

def is5AP5 (u0 u1 u2 u3 u4 : Nat) : Bool :=
  is4AP4 u0 u1 u2 u3 && is4AP4 u1 u2 u3 u4

theorem five_set_4ap_exclusivity {u0 u1 u2 u3 u4 : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) :
    let b0 := is4AP4 u1 u2 u3 u4
    let b1 := is4AP4 u0 u2 u3 u4
    let b2 := is4AP4 u0 u1 u3 u4
    let b3 := is4AP4 u0 u1 u2 u4
    let b4 := is4AP4 u0 u1 u2 u3
    (b1 = true → b0 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false) ∧
    (b2 = true → b0 = false ∧ b1 = false ∧ b3 = false ∧ b4 = false) ∧
    (b3 = true → b0 = false ∧ b1 = false ∧ b2 = false ∧ b4 = false) := by
  dsimp only
  simp only [is4AP4, Bool.and_eq_true, Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

/-- Universal 6-Bucket Theorem: EVERY strictly increasing 6-tuple contains AT MOST THREE 4-APs! -/
theorem six_set_4ap_count_le_3 {u0 u1 u2 u3 u4 u5 : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) (h45 : u4 < u5) :
    let bi (b : Bool) : Int := if b then 1 else 0
    let b03 := is4AP4 u0 u1 u2 u3
    let b14 := is4AP4 u1 u2 u3 u4
    let b25 := is4AP4 u2 u3 u4 u5
    let b04 := bi (is4AP4 u0 u1 u2 u4) + bi (is4AP4 u0 u1 u3 u4) + bi (is4AP4 u0 u2 u3 u4)
    let b15 := bi (is4AP4 u1 u2 u3 u5) + bi (is4AP4 u1 u2 u4 u5) + bi (is4AP4 u1 u3 u4 u5)
    let b05 := bi (is4AP4 u0 u1 u2 u5) + bi (is4AP4 u0 u1 u3 u5) + bi (is4AP4 u0 u1 u4 u5)
             + bi (is4AP4 u0 u2 u3 u5) + bi (is4AP4 u0 u2 u4 u5) + bi (is4AP4 u0 u3 u4 u5)
    bi b03 + bi b14 + bi b25 + b04 + b15 + b05 ≤ 3 := by
  dsimp only
  have hb04_le : (if is4AP4 u0 u1 u2 u4 = true then (1 : Int) else 0) +
                 (if is4AP4 u0 u1 u3 u4 = true then 1 else 0) +
                 (if is4AP4 u0 u2 u3 u4 = true then 1 else 0) ≤ 1 := by
    have e := five_set_4ap_exclusivity h01 h12 h23 h34
    cases h1 : is4AP4 u0 u1 u2 u4 <;> cases h2 : is4AP4 u0 u1 u3 u4 <;> cases h3 : is4AP4 u0 u2 u3 u4 <;> simp_all
  have hb15_le : (if is4AP4 u1 u2 u3 u5 = true then (1 : Int) else 0) +
                 (if is4AP4 u1 u2 u4 u5 = true then 1 else 0) +
                 (if is4AP4 u1 u3 u4 u5 = true then 1 else 0) ≤ 1 := by
    have e := five_set_4ap_exclusivity h12 h23 h34 h45
    cases h1 : is4AP4 u1 u2 u3 u5 <;> cases h2 : is4AP4 u1 u2 u4 u5 <;> cases h3 : is4AP4 u1 u3 u4 u5 <;> simp_all
  have hb05_le : (if is4AP4 u0 u1 u2 u5 = true then (1 : Int) else 0) +
                 (if is4AP4 u0 u1 u3 u5 = true then 1 else 0) +
                 (if is4AP4 u0 u1 u4 u5 = true then 1 else 0) +
                 (if is4AP4 u0 u2 u3 u5 = true then 1 else 0) +
                 (if is4AP4 u0 u2 u4 u5 = true then 1 else 0) +
                 (if is4AP4 u0 u3 u4 u5 = true then 1 else 0) ≤ 1 := by
    have huniq : ∀ x y z w : Nat,
        is4AP4 u0 x y u5 = true → is4AP4 u0 z w u5 = true →
        u0 < x → x < y → y < u5 → u0 < z → z < w → w < u5 → x = z ∧ y = w := by
      intro x y z w h1 h2 _ _ _ _ _ _
      simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at h1 h2; omega
    by_cases c1 : is4AP4 u0 u1 u2 u5 = true
    · have c2 : ¬ is4AP4 u0 u1 u3 u5 = true := fun h => by have := huniq u1 u2 u1 u3 c1 h h01 h12 (by omega) h01 (by omega) (by omega); omega
      have c3 : ¬ is4AP4 u0 u1 u4 u5 = true := fun h => by have := huniq u1 u2 u1 u4 c1 h h01 h12 (by omega) h01 (by omega) h45; omega
      have c4 : ¬ is4AP4 u0 u2 u3 u5 = true := fun h => by have := huniq u1 u2 u2 u3 c1 h h01 h12 (by omega) (by omega) h23 (by omega); omega
      have c5 : ¬ is4AP4 u0 u2 u4 u5 = true := fun h => by have := huniq u1 u2 u2 u4 c1 h h01 h12 (by omega) (by omega) (by omega) h45; omega
      have c6 : ¬ is4AP4 u0 u3 u4 u5 = true := fun h => by have := huniq u1 u2 u3 u4 c1 h h01 h12 (by omega) (by omega) h34 h45; omega
      simp [c1, c2, c3, c4, c5, c6]
    · by_cases c2 : is4AP4 u0 u1 u3 u5 = true
      · have c3 : ¬ is4AP4 u0 u1 u4 u5 = true := fun h => by have := huniq u1 u3 u1 u4 c2 h h01 (by omega) (by omega) h01 (by omega) h45; omega
        have c4 : ¬ is4AP4 u0 u2 u3 u5 = true := fun h => by have := huniq u1 u3 u2 u3 c2 h h01 (by omega) (by omega) (by omega) h23 (by omega); omega
        have c5 : ¬ is4AP4 u0 u2 u4 u5 = true := fun h => by have := huniq u1 u3 u2 u4 c2 h h01 (by omega) (by omega) (by omega) (by omega) h45; omega
        have c6 : ¬ is4AP4 u0 u3 u4 u5 = true := fun h => by have := huniq u1 u3 u3 u4 c2 h h01 (by omega) (by omega) (by omega) h34 h45; omega
        simp [c1, c2, c3, c4, c5, c6]
      · by_cases c3 : is4AP4 u0 u1 u4 u5 = true
        · have c4 : ¬ is4AP4 u0 u2 u3 u5 = true := fun h => by have := huniq u1 u4 u2 u3 c3 h h01 (by omega) h45 (by omega) h23 (by omega); omega
          have c5 : ¬ is4AP4 u0 u2 u4 u5 = true := fun h => by have := huniq u1 u4 u2 u4 c3 h h01 (by omega) h45 (by omega) (by omega) h45; omega
          have c6 : ¬ is4AP4 u0 u3 u4 u5 = true := fun h => by have := huniq u1 u4 u3 u4 c3 h h01 (by omega) h45 (by omega) h34 h45; omega
          simp [c1, c2, c3, c4, c5, c6]
        · by_cases c4 : is4AP4 u0 u2 u3 u5 = true
          · have c5 : ¬ is4AP4 u0 u2 u4 u5 = true := fun h => by have := huniq u2 u3 u2 u4 c4 h (by omega) h23 (by omega) (by omega) (by omega) h45; omega
            have c6 : ¬ is4AP4 u0 u3 u4 u5 = true := fun h => by have := huniq u2 u3 u3 u4 c4 h (by omega) h23 (by omega) (by omega) h34 h45; omega
            simp [c1, c2, c3, c4, c5, c6]
          · by_cases c5 : is4AP4 u0 u2 u4 u5 = true
            · have c6 : ¬ is4AP4 u0 u3 u4 u5 = true := fun h => by have := huniq u2 u4 u3 u4 c5 h (by omega) (by omega) h45 (by omega) h34 h45; omega
              simp [c1, c2, c3, c4, c5, c6]
            · by_cases c6 : is4AP4 u0 u3 u4 u5 = true <;> simp [c1, c2, c3, c4, c5, c6]
  have e04 := five_set_4ap_exclusivity h01 h12 h23 h34
  have e15 := five_set_4ap_exclusivity h12 h23 h34 h45
  have h6ap : is4AP4 u0 u1 u2 u3 = true → is4AP4 u1 u2 u3 u4 = true → is4AP4 u2 u3 u4 u5 = true →
      (if is4AP4 u0 u1 u2 u5 = true then (1 : Int) else 0) +
      (if is4AP4 u0 u1 u3 u5 = true then 1 else 0) +
      (if is4AP4 u0 u1 u4 u5 = true then 1 else 0) +
      (if is4AP4 u0 u2 u3 u5 = true then 1 else 0) +
      (if is4AP4 u0 u2 u4 u5 = true then 1 else 0) +
      (if is4AP4 u0 u3 u4 u5 = true then 1 else 0) = 0 := by
    intro a1 a2 a3
    simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at a1 a2 a3
    have f1 : is4AP4 u0 u1 u2 u5 = false := by simp only [is4AP4, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have f2 : is4AP4 u0 u1 u3 u5 = false := by simp only [is4AP4, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have f3 : is4AP4 u0 u1 u4 u5 = false := by simp only [is4AP4, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have f4 : is4AP4 u0 u2 u3 u5 = false := by simp only [is4AP4, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have f5 : is4AP4 u0 u2 u4 u5 = false := by simp only [is4AP4, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have f6 : is4AP4 u0 u3 u4 u5 = false := by simp only [is4AP4, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    simp [f1, f2, f3, f4, f5, f6]
  by_cases h04_pos : is4AP4 u0 u1 u2 u4 = true ∨ is4AP4 u0 u1 u3 u4 = true ∨ is4AP4 u0 u2 u3 u4 = true
  · have hz03 : is4AP4 u0 u1 u2 u3 = false := by
      rcases h04_pos with h | h | h
      · exact (e04.2.2 h).2.2.2
      · exact (e04.2.1 h).2.2.2
      · exact (e04.1 h).2.2.2
    have hz14 : is4AP4 u1 u2 u3 u4 = false := by
      rcases h04_pos with h | h | h
      · exact (e04.2.2 h).1
      · exact (e04.2.1 h).1
      · exact (e04.1 h).1
    have h25b : (if is4AP4 u2 u3 u4 u5 = true then (1 : Int) else 0) +
        ((if is4AP4 u1 u2 u3 u5 = true then 1 else 0) +
         (if is4AP4 u1 u2 u4 u5 = true then 1 else 0) +
         (if is4AP4 u1 u3 u4 u5 = true then 1 else 0)) ≤ 1 := by
      by_cases h15_pos : is4AP4 u1 u2 u3 u5 = true ∨ is4AP4 u1 u2 u4 u5 = true ∨ is4AP4 u1 u3 u4 u5 = true
      · have hz25 : is4AP4 u2 u3 u4 u5 = false := by
          rcases h15_pos with h | h | h
          · exact (e15.2.2 h).1
          · exact (e15.2.1 h).1
          · exact (e15.1 h).1
        simp only [hz25, Bool.false_eq_true, ite_false]; omega
      · have f1 : is4AP4 u1 u2 u3 u5 = false := Bool.eq_false_iff.mpr (fun h => h15_pos (Or.inl h))
        have f2 : is4AP4 u1 u2 u4 u5 = false := Bool.eq_false_iff.mpr (fun h => h15_pos (Or.inr (Or.inl h)))
        have f3 : is4AP4 u1 u3 u4 u5 = false := Bool.eq_false_iff.mpr (fun h => h15_pos (Or.inr (Or.inr h)))
        simp only [f1, f2, f3, Bool.false_eq_true, ite_false]
        split <;> omega
    simp only [hz03, hz14, Bool.false_eq_true, ite_false]
    omega
  · have f04a : is4AP4 u0 u1 u2 u4 = false := Bool.eq_false_iff.mpr (fun h => h04_pos (Or.inl h))
    have f04b : is4AP4 u0 u1 u3 u4 = false := Bool.eq_false_iff.mpr (fun h => h04_pos (Or.inr (Or.inl h)))
    have f04c : is4AP4 u0 u2 u3 u4 = false := Bool.eq_false_iff.mpr (fun h => h04_pos (Or.inr (Or.inr h)))
    simp only [f04a, f04b, f04c, Bool.false_eq_true, ite_false]
    by_cases h15_pos : is4AP4 u1 u2 u3 u5 = true ∨ is4AP4 u1 u2 u4 u5 = true ∨ is4AP4 u1 u3 u4 u5 = true
    · have hz14 : is4AP4 u1 u2 u3 u4 = false := by
        rcases h15_pos with h | h | h
        · exact (e15.2.2 h).2.2.2
        · exact (e15.2.1 h).2.2.2
        · exact (e15.1 h).2.2.2
      have hz25 : is4AP4 u2 u3 u4 u5 = false := by
        rcases h15_pos with h | h | h
        · exact (e15.2.2 h).1
        · exact (e15.2.1 h).1
        · exact (e15.1 h).1
      simp only [hz14, hz25, Bool.false_eq_true, ite_false]
      split <;> omega
    · have f15a : is4AP4 u1 u2 u3 u5 = false := Bool.eq_false_iff.mpr (fun h => h15_pos (Or.inl h))
      have f15b : is4AP4 u1 u2 u4 u5 = false := Bool.eq_false_iff.mpr (fun h => h15_pos (Or.inr (Or.inl h)))
      have f15c : is4AP4 u1 u3 u4 u5 = false := Bool.eq_false_iff.mpr (fun h => h15_pos (Or.inr (Or.inr h)))
      simp only [f15a, f15b, f15c, Bool.false_eq_true, ite_false]
      by_cases a1 : is4AP4 u0 u1 u2 u3 = true
      · by_cases a2 : is4AP4 u1 u2 u3 u4 = true
        · by_cases a3 : is4AP4 u2 u3 u4 u5 = true
          · rw [h6ap a1 a2 a3]; simp [a1, a2, a3]
          · rw [ite_eq_left a1, ite_eq_left a2, ite_eq_right a3]; omega
        · rw [ite_eq_left a1, ite_eq_right a2]; split <;> omega
      · rw [ite_eq_right a1]; split <;> split <;> omega

/-! ## Section 2: Exact `deltaW` Evaluation & Symmetry -/

theorem chiEval_symm (inI inJ : Nat → Bool) (f : List Nat → Int) (U : List Nat) :
    chiEval inI inJ f U = chiEval inJ inI f U := by
  induction U generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [chiEval]
    rw [ih (fun S => f (x :: S)), ih f]
    cases inI x <;> cases inJ x <;> rfl

theorem unionRow3_symm {N : Nat} {I J : Row3} (hI : I.valid N) (hJ : J.valid N) :
    unionRow3 I J = unionRow3 J I := by
  apply strictlySorted_ext
    (strictlySorted_unionSorted (strictlySorted_row3_toList hJ))
    (strictlySorted_unionSorted (strictlySorted_row3_toList hI))
  intro z
  rw [memNat_unionSorted, memNat_unionSorted]
  exact Bool.or_comm _ _

theorem deltaW_symm {N : Nat} {I J : Row3} (hI : I.valid N) (hJ : J.valid N) :
    deltaW N I J = deltaW N J I := by
  unfold deltaW
  rw [unionRow3_symm hI hJ, chiEval_symm]

theorem chiEval_eq_zero_of_all_zero (inI inJ : Nat → Bool) (f : List Nat → Int) (U : List Nat)
    (hz : ∀ S : List Nat, S.length ≤ U.length → f S = 0) :
    chiEval inI inJ f U = 0 := by
  induction U generalizing f with
  | nil => exact hz [] (Nat.le_refl 0)
  | cons x xs ih =>
    simp only [chiEval]
    have h1 := ih (fun S => f (x :: S)) (fun S hS => hz (x :: S) (by simp; omega))
    have h2 := ih f (fun S hS => hz S (by simp; omega))
    rw [h1, h2]
    cases inI x <;> cases inJ x <;> rfl

theorem fPert_len_le_3 (N : Nat) {S : List Nat} (hlen : S.length ≤ 3) : fPert N S = 0 := by
  unfold fPert
  rw [has4APList_len_le_3 hlen]
  have h6 : (S.length == 6) = false := by
    cases h : (S.length == 6) with
    | false => rfl
    | true => have := eq_of_beq h; omega
  simp [h6]

theorem deltaW_eq_zero_of_union_le_3 (N : Nat) {I J : Row3}
    (hlen : (unionRow3 I J).length ≤ 3) : deltaW N I J = 0 :=
  chiEval_eq_zero_of_all_zero _ _ _ _ (fun _ hS => fPert_len_le_3 N (Nat.le_trans hS hlen))

theorem length_insSorted_le (x : Nat) (xs : List Nat) : (insSorted x xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [insSorted]
  | cons y ys ih =>
    simp only [insSorted]
    split
    · simp
    · split
      · simp
      · simp; omega

theorem length_unionSorted_le (xs ys : List Nat) :
    (unionSorted xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons x xs ih =>
    simp only [unionSorted, List.length_cons]
    have h1 := ih (insSorted x ys)
    have h2 := length_insSorted_le x ys
    omega

theorem deltaW_empty_left (N : Nat) (J : Row3) : deltaW N .empty J = 0 := by
  apply deltaW_eq_zero_of_union_le_3
  have hle := length_unionSorted_le Row3.empty.toList J.toList
  have hJ : J.toList.length ≤ 3 := by cases J <;> simp [Row3.toList]
  have hE : Row3.empty.toList.length = 0 := rfl
  unfold unionRow3; omega

theorem deltaW_empty_right (N : Nat) (I : Row3) : deltaW N I .empty = 0 := by
  apply deltaW_eq_zero_of_union_le_3
  have hle := length_unionSorted_le I.toList Row3.empty.toList
  have hI : I.toList.length ≤ 3 := by cases I <;> simp [Row3.toList]
  have hE : Row3.empty.toList.length = 0 := rfl
  unfold unionRow3; omega

theorem deltaW_one_one (N i j : Nat) : deltaW N (.one i) (.one j) = 0 := by
  apply deltaW_eq_zero_of_union_le_3
  have := length_unionSorted_le (Row3.one i).toList (Row3.one j).toList
  simp [Row3.toList] at this; exact Nat.le_trans this (by omega)

theorem deltaW_one_two (N i a b : Nat) : deltaW N (.one i) (.two a b) = 0 := by
  apply deltaW_eq_zero_of_union_le_3
  have := length_unionSorted_le (Row3.one i).toList (Row3.two a b).toList
  simp [Row3.toList] at this; exact this

theorem deltaW_two_one (N a b i : Nat) : deltaW N (.two a b) (.one i) = 0 := by
  apply deltaW_eq_zero_of_union_le_3
  have := length_unionSorted_le (Row3.two a b).toList (Row3.one i).toList
  simp [Row3.toList] at this; exact this

theorem chiEval_len4 (inI inJ : Nat → Bool) (f : List Nat → Int) (u0 u1 u2 u3 : Nat)
    (hf3 : ∀ S : List Nat, S.length ≤ 3 → f S = 0)
    (hcov : ∀ x ∈ [u0, u1, u2, u3], inI x = true ∨ inJ x = true) :
    chiEval inI inJ f [u0, u1, u2, u3] =
      (if inI u0 && inJ u0 then 15 else 1) *
      (if inI u1 && inJ u1 then 15 else 1) *
      (if inI u2 && inJ u2 then 15 else 1) *
      (if inI u3 && inJ u3 then 15 else 1) *
      f [u0, u1, u2, u3] := by
  have c0 := hcov u0 (by simp)
  have c1 := hcov u1 (by simp)
  have c2 := hcov u2 (by simp)
  have c3 := hcov u3 (by simp)
  have hz : ∀ g : List Nat → Int, (∀ S, S.length ≤ 3 → g S = 0) →
      ∀ xs : List Nat, xs.length ≤ 3 → chiEval inI inJ g xs = 0 :=
    fun g hg xs hxs => chiEval_eq_zero_of_all_zero inI inJ g xs (fun S hS => hg S (Nat.le_trans hS hxs))
  have step : ∀ (x : Nat) (xs : List Nat) (g : List Nat → Int),
      xs.length ≤ 3 → (∀ S, S.length ≤ 3 → g S = 0) → (inI x = true ∨ inJ x = true) →
      chiEval inI inJ g (x :: xs) =
        (if inI x && inJ x then 15 else 1) * chiEval inI inJ (fun S => g (x :: S)) xs := by
    intro x xs g hxs hg hx
    simp only [chiEval]
    rw [hz g hg xs hxs]
    cases hi : inI x <;> cases hj : inJ x
    · rw [hi, hj] at hx; rcases hx with h | h <;> cases h
    · simp
    · simp
    · simp
  rw [step u0 [u1, u2, u3] f (by simp) hf3 c0]
  have s1 : chiEval inI inJ (fun S => f (u0 :: S)) [u1, u2, u3] =
      (if inI u1 && inJ u1 then 15 else 1) * chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u2, u3] := by
    have hz1 : chiEval inI inJ (fun S => f (u0 :: S)) [u2, u3] = 0 :=
      chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: S) (by simp only [List.length_cons, List.length_nil] at hS ⊢; omega))
    rw [chiEval, hz1]
    cases hi : inI u1 <;> cases hj : inJ u1
    · rw [hi, hj] at c1; rcases c1 with h | h <;> cases h
    · simp
    · simp
    · simp
  rw [s1]
  have s2 : chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u2, u3] =
      (if inI u2 && inJ u2 then 15 else 1) *
      (if inI u3 && inJ u3 then 15 else 1) *
      f [u0, u1, u2, u3] := by
    simp only [chiEval]
    have z1 : f [u0, u1] = 0 := hf3 _ (by simp)
    have z2 : f [u0, u1, u2] = 0 := hf3 _ (by simp)
    have z3 : f [u0, u1, u3] = 0 := hf3 _ (by simp)
    rw [z1, z2, z3]
    cases hi2 : inI u2 <;> cases hj2 : inJ u2 <;> cases hi3 : inI u3 <;> cases hj3 : inJ u3
    all_goals try (rw [hi2, hj2] at c2; rcases c2 with h | h <;> cases h)
    all_goals try (rw [hi3, hj3] at c3; rcases c3 with h | h <;> cases h)
    all_goals simp; try ac_rfl
  rw [s2]; ac_rfl

/-- Exact (1, 3) cross-term evaluation: `deltaW N (.one i) (.three a b c) = if is4APTripleWith a b c i then -8 else 0`! -/
theorem deltaW_one_three {N i a b c : Nat} (hab : a < b) (hbc : b < c) :
    deltaW N (.one i) (.three a b c) = if is4APTripleWith a b c i then -8 else 0 := by
  unfold deltaW unionRow3
  dsimp only [Row3.toList, unionSorted, insSorted]
  have hf3 : ∀ S : List Nat, S.length ≤ 3 → fPert N S = 0 := fun _ hS => fPert_len_le_3 N hS
  have hcov : ∀ (u0 u1 u2 u3 : Nat),
      (∀ x ∈ [u0, u1, u2, u3], (Row3.one i).mem x = true ∨ (Row3.three a b c).mem x = true) →
      (u0 < u1) → (u1 < u2) → (u2 < u3) →
      (∀ x ∈ [u0, u1, u2, u3], ((Row3.one i).mem x && (Row3.three a b c).mem x) = false) →
      chiEval (fun x => (Row3.one i).mem x) (fun x => (Row3.three a b c).mem x) (fPert N) [u0, u1, u2, u3] =
      if is4AP4 u0 u1 u2 u3 then -8 else 0 := by
    intro u0 u1 u2 u3 hc h01 h12 h23 hdisj
    rw [chiEval_len4 _ _ _ u0 u1 u2 u3 hf3 hc]
    rw [hdisj u0 (by simp), hdisj u1 (by simp), hdisj u2 (by simp), hdisj u3 (by simp)]
    simp only [Bool.false_eq_true, ite_false, Int.one_mul, fPert, has4APList_len4 h01 h12 h23]
    cases is4AP4 u0 u1 u2 u3 <;> simp
  unfold is4APTripleWith
  by_cases h1 : i < a
  · rw [ite_eq_left h1, ite_eq_left h1]
    apply hcov i a b c _ h1 hab hbc
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] <;> omega
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [Row3.mem]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (i == a) = true
    · rw [ite_eq_left h2, ite_eq_left h2]
      exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun _ hS => fPert_len_le_3 N (Nat.le_trans hS (by simp)))
    · rw [ite_eq_right h2, ite_eq_right h2]
      have hai : a < i := by have : i ≠ a := fun e => h2 (beq_iff_eq.mpr e); omega
      by_cases h3 : i < b
      · rw [ite_eq_left h3, ite_eq_left h3]
        apply hcov a i b c _ hai h3 hbc
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            simp only [Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] <;> omega
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [Row3.mem]
      · rw [ite_eq_right h3, ite_eq_right h3]
        by_cases h4 : (i == b) = true
        · rw [ite_eq_left h4, ite_eq_left h4]
          exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun _ hS => fPert_len_le_3 N (Nat.le_trans hS (by simp)))
        · rw [ite_eq_right h4, ite_eq_right h4]
          have hbi : b < i := by have : i ≠ b := fun e => h4 (beq_iff_eq.mpr e); omega
          by_cases h5 : i < c
          · rw [ite_eq_left h5, ite_eq_left h5]
            apply hcov a b i c _ hab hbi h5
            · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl <;>
                simp only [Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] <;> omega
            · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> simp [Row3.mem]
          · rw [ite_eq_right h5, ite_eq_right h5]
            by_cases h6 : (i == c) = true
            · rw [ite_eq_left h6, ite_eq_left h6]
              exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun _ hS => fPert_len_le_3 N (Nat.le_trans hS (by simp)))
            · rw [ite_eq_right h6, ite_eq_right h6]
              have hci : c < i := by have : i ≠ c := fun e => h6 (beq_iff_eq.mpr e); omega
              apply hcov a b c i _ hab hbc hci
              · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl <;>
                  simp only [Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] <;> omega
              · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> simp [Row3.mem]

/-! ## Section 3: Exact `Q_1` Vertex-Completion SoS Split (`quadL3_muL3H4_eq_Q1_split`) -/

def Q1Sum (N : Nat) (W : Row3 → Int) : Int :=
  sumRange N (fun i =>
    (8 * W (.one i) - sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)) *
    (8 * W (.one i) - sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)))

theorem Q1Sum_nonneg (N : Nat) (W : Row3 → Int) : 0 ≤ Q1Sum N W :=
  sumRange_nonneg (fun _ _ => sq_nonneg _)

theorem quadL3_muL3H4_eq_Q1_split (N : Nat) (v : Row3 → Int) :
    let W := W3 N v
    quadL3 N (muL3H4 N) v =
      8 * (W .empty * W .empty)
      + 64 * sumRange N (fun i => W (.one i) * W (.one i))
      + Q1Sum N W
      + 2048 * sumPairs N (fun a b => W (.two a b) * W (.two a b))
      + 32768 * sumTriples N (fun a b c => W (.three a b c) * W (.three a b c))
      + sumPairs N (fun a b => sumPairs N (fun c d => W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d)))
      + 2 * sumPairs N (fun a b => sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z)))
      + sumTriples N (fun a b c => sumTriples N (fun x y z =>
          W (.three a b c) * W (.three x y z) * (deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z))) := by
  intro W
  rw [quadL3_muL3H4_eq_centered N v]
  have hsplit :
      sumRows3 N (fun I => sumRows3 N (fun J => W I * W J * (bernDiag I J + deltaW N I J))) =
      sumRows3 N (fun I => sumRows3 N (fun J => W I * W J * bernDiag I J))
      + sumRows3 N (fun I => sumRows3 N (fun J => W I * W J * deltaW N I J)) := by
    have hm : ∀ I J, W I * W J * (bernDiag I J + deltaW N I J) =
        W I * W J * bernDiag I J + W I * W J * deltaW N I J := fun I J => Int.mul_add _ _ _
    rw [sumRows3_congr (fun I _ => sumRows3_congr (fun J _ => hm I J)),
        sumRows3_congr (fun I _ => sumRows3_add_fn N _ _), sumRows3_add_fn]
  rw [hsplit]
  have hbern :
      sumRows3 N (fun I => sumRows3 N (fun J => W I * W J * bernDiag I J)) =
      8 * (W .empty * W .empty)
      + 128 * sumRange N (fun i => W (.one i) * W (.one i))
      + 2048 * sumPairs N (fun a b => W (.two a b) * W (.two a b))
      + 32768 * sumTriples N (fun a b c => W (.three a b c) * W (.three a b c)) := by
    dsimp only [sumRows3]
    have h0 : W .empty * W .empty * bernDiag .empty .empty
        + sumRange N (fun j => W .empty * W (.one j) * bernDiag .empty (.one j))
        + sumPairs N (fun c d => W .empty * W (.two c d) * bernDiag .empty (.two c d))
        + sumTriples N (fun x y z => W .empty * W (.three x y z) * bernDiag .empty (.three x y z)) =
        8 * (W .empty * W .empty) := by
      have z1 : sumRange N (fun j => W .empty * W (.one j) * bernDiag .empty (.one j)) = 0 :=
        sumRange_eq_zero (fun _ _ => by simp [bernDiag])
      have z2 : sumPairs N (fun c d => W .empty * W (.two c d) * bernDiag .empty (.two c d)) = 0 :=
        sumPairs_eq_zero (fun _ _ _ _ => by simp [bernDiag])
      have z3 : sumTriples N (fun x y z => W .empty * W (.three x y z) * bernDiag .empty (.three x y z)) = 0 :=
        sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [bernDiag])
      rw [z1, z2, z3]; simp only [bernDiag, ite_true]; omega
    have h1 : sumRange N (fun i =>
        W (.one i) * W .empty * bernDiag (.one i) .empty
        + sumRange N (fun j => W (.one i) * W (.one j) * bernDiag (.one i) (.one j))
        + sumPairs N (fun c d => W (.one i) * W (.two c d) * bernDiag (.one i) (.two c d))
        + sumTriples N (fun x y z => W (.one i) * W (.three x y z) * bernDiag (.one i) (.three x y z))) =
        128 * sumRange N (fun i => W (.one i) * W (.one i)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro i hi
      have z0 : bernDiag (.one i) .empty = 0 := rfl
      have z2 : sumPairs N (fun c d => W (.one i) * W (.two c d) * bernDiag (.one i) (.two c d)) = 0 :=
        sumPairs_eq_zero (fun _ _ _ _ => by simp [bernDiag])
      have z3 : sumTriples N (fun x y z => W (.one i) * W (.three x y z) * bernDiag (.one i) (.three x y z)) = 0 :=
        sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [bernDiag])
      have s1 : sumRange N (fun j => W (.one i) * W (.one j) * bernDiag (.one i) (.one j)) =
          128 * (W (.one i) * W (.one i)) := by
        have hc : ∀ j, j < N →
            W (.one i) * W (.one j) * bernDiag (.one i) (.one j) =
            if j = i then 128 * (W (.one i) * W (.one j)) else 0 := by
          intro j _
          by_cases hji : j = i
          · subst hji; simp only [bernDiag, ite_true]; ac_rfl
          · have hne : Row3.one i ≠ Row3.one j := fun h => hji (Row3.one.inj h).symm
            simp [bernDiag, hji, hne]
        rw [sumRange_congr hc, sumRange_single hi]
      rw [z0, Int.mul_zero, z2, z3, s1]; omega
    have h2 : sumPairs N (fun a b =>
        W (.two a b) * W .empty * bernDiag (.two a b) .empty
        + sumRange N (fun j => W (.two a b) * W (.one j) * bernDiag (.two a b) (.one j))
        + sumPairs N (fun c d => W (.two a b) * W (.two c d) * bernDiag (.two a b) (.two c d))
        + sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * bernDiag (.two a b) (.three x y z))) =
        2048 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
      rw [← sumPairs_mul_left]
      apply sumPairs_congr; intro a b hab hb
      have z0 : bernDiag (.two a b) .empty = 0 := rfl
      have z1 : sumRange N (fun j => W (.two a b) * W (.one j) * bernDiag (.two a b) (.one j)) = 0 :=
        sumRange_eq_zero (fun _ _ => by simp [bernDiag])
      have z3 : sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * bernDiag (.two a b) (.three x y z)) = 0 :=
        sumTriples_eq_zero (fun _ _ _ _ _ _ => by simp [bernDiag])
      have s2 : sumPairs N (fun c d => W (.two a b) * W (.two c d) * bernDiag (.two a b) (.two c d)) =
          2048 * (W (.two a b) * W (.two a b)) := by
        have hc : ∀ c d, c < d → d < N →
            W (.two a b) * W (.two c d) * bernDiag (.two a b) (.two c d) =
            if c = a ∧ d = b then 2048 * (W (.two a b) * W (.two c d)) else 0 := by
          intro c d _ _
          by_cases he : c = a ∧ d = b
          · obtain ⟨rfl, rfl⟩ := he; simp only [bernDiag, ite_true]; ac_rfl
          · have hne : Row3.two a b ≠ Row3.two c d := fun h => he (by cases h; exact ⟨rfl, rfl⟩)
            simp [bernDiag, he, hne]
        rw [sumPairs_congr hc, sumPairs_single hab hb]
      rw [z0, Int.mul_zero, z1, z3, s2]; omega
    have h3 : sumTriples N (fun a b c =>
        W (.three a b c) * W .empty * bernDiag (.three a b c) .empty
        + sumRange N (fun j => W (.three a b c) * W (.one j) * bernDiag (.three a b c) (.one j))
        + sumPairs N (fun u v => W (.three a b c) * W (.two u v) * bernDiag (.three a b c) (.two u v))
        + sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * bernDiag (.three a b c) (.three x y z))) =
        32768 * sumTriples N (fun a b c => W (.three a b c) * W (.three a b c)) := by
      rw [← sumTriples_mul_left]
      apply sumTriples_congr; intro a b c hab hbc hc
      have z0 : bernDiag (.three a b c) .empty = 0 := rfl
      have z1 : sumRange N (fun j => W (.three a b c) * W (.one j) * bernDiag (.three a b c) (.one j)) = 0 :=
        sumRange_eq_zero (fun _ _ => by simp [bernDiag])
      have z2 : sumPairs N (fun u v => W (.three a b c) * W (.two u v) * bernDiag (.three a b c) (.two u v)) = 0 :=
        sumPairs_eq_zero (fun _ _ _ _ => by simp [bernDiag])
      have s3 : sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * bernDiag (.three a b c) (.three x y z)) =
          32768 * (W (.three a b c) * W (.three a b c)) := by
        have hcc : ∀ x y z, x < y → y < z → z < N →
            W (.three a b c) * W (.three x y z) * bernDiag (.three a b c) (.three x y z) =
            if x = a ∧ y = b ∧ z = c then 32768 * (W (.three a b c) * W (.three x y z)) else 0 := by
          intro x y z _ _ _
          by_cases he : x = a ∧ y = b ∧ z = c
          · obtain ⟨rfl, rfl, rfl⟩ := he; simp only [bernDiag, ite_true]; ac_rfl
          · have hne : Row3.three a b c ≠ Row3.three x y z :=
              fun h => he (by cases h; exact ⟨rfl, rfl, rfl⟩)
            simp [bernDiag, he, hne]
        rw [sumTriples_congr hcc, sumTriples_single hab hbc hc]
      rw [z0, Int.mul_zero, z1, z2, s3]; omega
    rw [h0, h1, h2, h3]
  have hdelta :
      sumRows3 N (fun I => sumRows3 N (fun J => W I * W J * deltaW N I J)) =
      -16 * sumRange N (fun i => W (.one i) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0))
      + sumPairs N (fun a b => sumPairs N (fun c d => W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d)))
      + 2 * sumPairs N (fun a b => sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z)))
      + sumTriples N (fun a b c => sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z))) := by
    dsimp only [sumRows3]
    have zE : W .empty * W .empty * deltaW N .empty .empty
        + sumRange N (fun j => W .empty * W (.one j) * deltaW N .empty (.one j))
        + sumPairs N (fun c d => W .empty * W (.two c d) * deltaW N .empty (.two c d))
        + sumTriples N (fun x y z => W .empty * W (.three x y z) * deltaW N .empty (.three x y z)) = 0 := by
      rw [deltaW_empty_left, Int.mul_zero,
          sumRange_eq_zero (fun _ _ => by rw [deltaW_empty_left, Int.mul_zero]),
          sumPairs_eq_zero (fun _ _ _ _ => by rw [deltaW_empty_left, Int.mul_zero]),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => by rw [deltaW_empty_left, Int.mul_zero])]; rfl
    have s13 : sumRange N (fun i =>
        W (.one i) * W .empty * deltaW N (.one i) .empty
        + sumRange N (fun j => W (.one i) * W (.one j) * deltaW N (.one i) (.one j))
        + sumPairs N (fun c d => W (.one i) * W (.two c d) * deltaW N (.one i) (.two c d))
        + sumTriples N (fun a b c => W (.one i) * W (.three a b c) * deltaW N (.one i) (.three a b c))) =
        -8 * sumRange N (fun i => W (.one i) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro i _
      rw [deltaW_empty_right, Int.mul_zero,
          sumRange_eq_zero (fun _ _ => by rw [deltaW_one_one, Int.mul_zero]),
          sumPairs_eq_zero (fun _ _ _ _ => by rw [deltaW_one_two, Int.mul_zero])]
      have ht : sumTriples N (fun a b c => W (.one i) * W (.three a b c) * deltaW N (.one i) (.three a b c)) =
          (-8 * W (.one i)) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0) := by
        rw [← sumTriples_mul_left]
        apply sumTriples_congr; intro a b c hab hbc _
        rw [deltaW_one_three hab hbc]
        cases is4APTripleWith a b c i <;> simp <;> ac_rfl
      rw [ht]
      have ha : (-8 * W (.one i)) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0) =
          -8 * (W (.one i) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)) := by ac_rfl
      omega
    have s2 : sumPairs N (fun a b =>
        W (.two a b) * W .empty * deltaW N (.two a b) .empty
        + sumRange N (fun j => W (.two a b) * W (.one j) * deltaW N (.two a b) (.one j))
        + sumPairs N (fun c d => W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d))
        + sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z))) =
        sumPairs N (fun a b => sumPairs N (fun c d => W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d)))
        + sumPairs N (fun a b => sumTriples N (fun x y z => W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z))) := by
      rw [← sumPairs_add_fn]
      apply sumPairs_congr; intro a b _ _
      rw [deltaW_empty_right, Int.mul_zero,
          sumRange_eq_zero (fun _ _ => by rw [deltaW_two_one, Int.mul_zero])]; omega
    have s3 : sumTriples N (fun a b c =>
        W (.three a b c) * W .empty * deltaW N (.three a b c) .empty
        + sumRange N (fun j => W (.three a b c) * W (.one j) * deltaW N (.three a b c) (.one j))
        + sumPairs N (fun u v => W (.three a b c) * W (.two u v) * deltaW N (.three a b c) (.two u v))
        + sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z))) =
        -8 * sumRange N (fun i => W (.one i) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0))
        + sumPairs N (fun u v => sumTriples N (fun a b c => W (.two u v) * W (.three a b c) * deltaW N (.two u v) (.three a b c)))
        + sumTriples N (fun a b c => sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z))) := by
      have h0 : ∀ a b c, a < b → b < c → c < N →
          W (.three a b c) * W .empty * deltaW N (.three a b c) .empty
          + sumRange N (fun j => W (.three a b c) * W (.one j) * deltaW N (.three a b c) (.one j))
          + sumPairs N (fun u v => W (.three a b c) * W (.two u v) * deltaW N (.three a b c) (.two u v))
          + sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z)) =
          sumRange N (fun j => W (.one j) * W (.three a b c) * deltaW N (.one j) (.three a b c))
          + sumPairs N (fun u v => W (.two u v) * W (.three a b c) * deltaW N (.two u v) (.three a b c))
          + sumTriples N (fun x y z => W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z)) := by
        intro a b c hab hbc hc
        rw [deltaW_empty_right, Int.mul_zero]
        have e1 : sumRange N (fun j => W (.three a b c) * W (.one j) * deltaW N (.three a b c) (.one j)) =
            sumRange N (fun j => W (.one j) * W (.three a b c) * deltaW N (.one j) (.three a b c)) :=
          sumRange_congr (fun j hj => by
            rw [deltaW_symm (show (Row3.three a b c).valid N from ⟨hab, hbc, hc⟩) (show (Row3.one j).valid N from hj)]; ac_rfl)
        have e2 : sumPairs N (fun u v => W (.three a b c) * W (.two u v) * deltaW N (.three a b c) (.two u v)) =
            sumPairs N (fun u v => W (.two u v) * W (.three a b c) * deltaW N (.two u v) (.three a b c)) :=
          sumPairs_congr (fun u v huv hv => by
            rw [deltaW_symm (show (Row3.three a b c).valid N from ⟨hab, hbc, hc⟩) (show (Row3.two u v).valid N from ⟨huv, hv⟩)]; ac_rfl)
        rw [e1, e2]; omega
      rw [sumTriples_congr h0, sumTriples_add_fn, sumTriples_add_fn,
          sumTriples_swap_sumRange, sumTriples_swap_sumPairs]
      have h31 : sumRange N (fun j => sumTriples N (fun a b c => W (.one j) * W (.three a b c) * deltaW N (.one j) (.three a b c))) =
          -8 * sumRange N (fun j => W (.one j) * sumTriples N (fun a b c => if is4APTripleWith a b c j then W (.three a b c) else 0)) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro j _
        have ht : sumTriples N (fun a b c => W (.one j) * W (.three a b c) * deltaW N (.one j) (.three a b c)) =
            (-8 * W (.one j)) * sumTriples N (fun a b c => if is4APTripleWith a b c j then W (.three a b c) else 0) := by
          rw [← sumTriples_mul_left]
          apply sumTriples_congr; intro a b c hab hbc _
          rw [deltaW_one_three hab hbc]
          cases is4APTripleWith a b c j <;> simp <;> ac_rfl
        rw [ht]; ac_rfl
      rw [h31]
    rw [zE, s13, s2, s3]; omega
  have hQ1 :
      Q1Sum N W =
      64 * sumRange N (fun i => W (.one i) * W (.one i))
      - 16 * sumRange N (fun i => W (.one i) * sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0))
      + sumTriples N (fun a b c => sumTriples N (fun x y z =>
          W (.three a b c) * W (.three x y z) * commonComp N a b c x y z)) := by
    unfold Q1Sum
    have hsq_id : ∀ x y : Int, (8 * x - y) * (8 * x - y) = 64 * (x * x) - 16 * (x * y) + y * y := by
      intro x y
      have hsub : (8 * x - y) * (8 * x - y) = (8 * x) * (8 * x) - (8 * x) * y - y * (8 * x) + y * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h1 : (8 * x) * (8 * x) = 64 * (x * x) := by
        have : (8 * x) * (8 * x) = (8 * 8) * (x * x) := by ac_rfl
        rw [this]; rfl
      have h2 : (8 * x) * y = 8 * (x * y) := by ac_rfl
      have h3 : y * (8 * x) = 8 * (x * y) := by ac_rfl
      rw [hsub, h1, h2, h3]; omega
    rw [sumRange_congr (fun i _ => hsq_id _ _), sumRange_add_fn, sumRange_sub_fn,
        sumRange_mul_left, sumRange_mul_left]
    have hsq :
        sumRange N (fun i =>
          (sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)) *
          (sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0))) =
        sumTriples N (fun a b c => sumTriples N (fun x y z =>
          W (.three a b c) * W (.three x y z) * commonComp N a b c x y z)) := by
      have hmul : ∀ i, i < N →
          (sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)) *
          (sumTriples N (fun a b c => if is4APTripleWith a b c i then W (.three a b c) else 0)) =
          sumTriples N (fun a b c => sumTriples N (fun x y z =>
            W (.three a b c) * W (.three x y z) *
            bInt (is4APTripleWith a b c i = true ∧ is4APTripleWith x y z i = true))) := by
        intro i _
        rw [← sumTriples_mul_right]
        apply sumTriples_congr; intro a b c _ _ _
        rw [← sumTriples_mul_left]
        apply sumTriples_congr; intro x y z _ _ _
        by_cases h1 : is4APTripleWith a b c i = true <;>
        by_cases h2 : is4APTripleWith x y z i = true <;>
        simp [bInt, h1, h2]
      rw [sumRange_congr hmul, ← sumTriples_swap_sumRange]
      apply sumTriples_congr; intro a b c _ _ _
      rw [← sumTriples_swap_sumRange]
      apply sumTriples_congr; intro x y z _ _ _
      rw [sumRange_mul_left]; rfl
    rw [hsq]
  have hsub3 :
      sumTriples N (fun a b c => sumTriples N (fun x y z =>
        W (.three a b c) * W (.three x y z) * (deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z))) =
      sumTriples N (fun a b c => sumTriples N (fun x y z =>
        W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z)))
      - sumTriples N (fun a b c => sumTriples N (fun x y z =>
        W (.three a b c) * W (.three x y z) * commonComp N a b c x y z)) := by
    have hm : ∀ a b c x y z,
        W (.three a b c) * W (.three x y z) * (deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z) =
        W (.three a b c) * W (.three x y z) * deltaW N (.three a b c) (.three x y z)
        - W (.three a b c) * W (.three x y z) * commonComp N a b c x y z :=
      fun _ _ _ _ _ _ => Int.mul_sub _ _ _
    rw [sumTriples_congr (fun a b c _ _ _ => sumTriples_congr (fun x y z _ _ _ => hm a b c x y z)),
        sumTriples_congr (fun a b c _ _ _ => sumTriples_sub_fn N _ _), sumTriples_sub_fn]
  rw [hbern, hdelta, hQ1, hsub3]; omega

/-! ## Section 4: The 4 Elementary Combinatorial Counting Lemmas (All N : Nat) -/

theorem disjoint_of_length_unionSorted {A B : List Nat}
    (hA : StrictlySorted A) (hB : StrictlySorted B)
    (hlen : (unionSorted A B).length = A.length + B.length) :
    ∀ w, memNat w A = true → memNat w B = false := by
  have hs := length_unionSorted_add_inter A B hA hB
  have hcb0 : countBoth (fun x => memNat x A) (fun x => memNat x B) (unionSorted A B) = 0 := by omega
  intro w hw
  cases hB' : memNat w B with
  | false => rfl
  | true =>
    exfalso
    have hmemU : memNat w (unionSorted A B) = true := by rw [memNat_unionSorted, hw]; rfl
    have hpos : ∀ (L : List Nat), memNat w L = true →
        0 < countBoth (fun z => memNat z A) (fun z => memNat z B) L := by
      intro L
      induction L with
      | nil => intro hm; simp [memNat] at hm
      | cons x xs ih =>
        intro hm
        simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
        simp only [countBoth]
        rcases hm with rfl | hm'
        · simp [hw, hB']; omega
        · have := ih hm'; omega
    have := hpos _ hmemU; omega

theorem unionSorted_cancel_disjoint {A B1 B2 : List Nat}
    (hA : StrictlySorted A) (hB1 : StrictlySorted B1) (hB2 : StrictlySorted B2)
    (hl1 : (unionSorted A B1).length = A.length + B1.length)
    (hl2 : (unionSorted A B2).length = A.length + B2.length)
    (heq : unionSorted A B1 = unionSorted A B2) : B1 = B2 := by
  have d1 := disjoint_of_length_unionSorted hA hB1 hl1
  have d2 := disjoint_of_length_unionSorted hA hB2 hl2
  apply strictlySorted_ext hB1 hB2
  intro z
  have hz := congrArg (memNat z) heq
  rw [memNat_unionSorted, memNat_unionSorted] at hz
  cases hAz : memNat z A with
  | true => rw [d1 z hAz, d2 z hAz]
  | false => simp only [hAz, Bool.false_or] at hz; exact hz

theorem sumRange_is4APTripleWith_le_2 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumRange N (fun i => bInt (is4APTripleWith a b c i = true)) ≤ 2 := by
  let P0 (i : Nat) : Prop := (i : Int) = 2 * (a : Int) - (b : Int) ∧ (b : Int) - (a : Int) = (c : Int) - (b : Int)
  let P1 (i : Nat) : Prop := 2 * (i : Int) = (a : Int) + (b : Int) ∧ (b : Int) - (a : Int) = 2 * ((c : Int) - (b : Int))
  let P2 (i : Nat) : Prop := 2 * (i : Int) = (b : Int) + (c : Int) ∧ 2 * ((b : Int) - (a : Int)) = (c : Int) - (b : Int)
  let P3 (i : Nat) : Prop := (i : Int) = 2 * (c : Int) - (b : Int) ∧ (b : Int) - (a : Int) = (c : Int) - (b : Int)
  have hcov : ∀ i, i < N →
      bInt (is4APTripleWith a b c i = true) ≤
        if (b : Int) - (a : Int) = (c : Int) - (b : Int) then bInt (P0 i) + bInt (P3 i)
        else bInt (P1 i) + bInt (P2 i) := by
    intro i _
    by_cases h4 : is4APTripleWith a b c i = true
    · rw [bInt_pos h4]
      unfold is4APTripleWith at h4
      by_cases hlt0 : i < a
      · rw [ite_eq_left hlt0] at h4
        simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at h4
        have heq : (b : Int) - (a : Int) = (c : Int) - (b : Int) := by omega
        have hp0 : P0 i := by dsimp only [P0]; omega
        rw [ite_eq_left heq, bInt_pos hp0]; have := bInt_nonneg (P3 i); omega
      · rw [ite_eq_right hlt0] at h4
        by_cases he0 : (i == a) = true
        · rw [ite_eq_left he0] at h4; cases h4
        · rw [ite_eq_right he0] at h4
          have hai : a < i := by have : i ≠ a := fun e => he0 (beq_iff_eq.mpr e); omega
          by_cases hlt1 : i < b
          · rw [ite_eq_left hlt1] at h4
            simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at h4
            have hne : ¬ ((b : Int) - (a : Int) = (c : Int) - (b : Int)) := by omega
            have hp1 : P1 i := by dsimp only [P1]; omega
            rw [ite_eq_right hne, bInt_pos hp1]; have := bInt_nonneg (P2 i); omega
          · rw [ite_eq_right hlt1] at h4
            by_cases he1 : (i == b) = true
            · rw [ite_eq_left he1] at h4; cases h4
            · rw [ite_eq_right he1] at h4
              have hbi : b < i := by have : i ≠ b := fun e => he1 (beq_iff_eq.mpr e); omega
              by_cases hlt2 : i < c
              · rw [ite_eq_left hlt2] at h4
                simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at h4
                have hne : ¬ ((b : Int) - (a : Int) = (c : Int) - (b : Int)) := by omega
                have hp2 : P2 i := by dsimp only [P2]; omega
                rw [ite_eq_right hne, bInt_pos hp2]; have := bInt_nonneg (P1 i); omega
              · rw [ite_eq_right hlt2] at h4
                by_cases he2 : (i == c) = true
                · rw [ite_eq_left he2] at h4; cases h4
                · rw [ite_eq_right he2] at h4
                  have hci : c < i := by have : i ≠ c := fun e => he2 (beq_iff_eq.mpr e); omega
                  simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at h4
                  have heq : (b : Int) - (a : Int) = (c : Int) - (b : Int) := by omega
                  have hp3 : P3 i := by dsimp only [P3]; omega
                  rw [ite_eq_left heq, bInt_pos hp3]; have := bInt_nonneg (P0 i); omega
    · rw [bInt_neg h4]
      split
      · have := bInt_nonneg (P0 i); have := bInt_nonneg (P3 i); omega
      · have := bInt_nonneg (P1 i); have := bInt_nonneg (P2 i); omega
  have hle := sumRange_le hcov
  by_cases heq : (b : Int) - (a : Int) = (c : Int) - (b : Int)
  · have hr : sumRange N (fun i => if (b : Int) - (a : Int) = (c : Int) - (b : Int) then bInt (P0 i) + bInt (P3 i) else bInt (P1 i) + bInt (P2 i)) =
        sumRange N (fun i => bInt (P0 i)) + sumRange N (fun i => bInt (P3 i)) := by
      rw [← sumRange_add_fn]; exact sumRange_congr (fun _ _ => ite_eq_left heq)
    have u0 : sumRange N (fun i => bInt (P0 i)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by dsimp only [P0] at h1 h2; omega)
    have u3 : sumRange N (fun i => bInt (P3 i)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by dsimp only [P3] at h1 h2; omega)
    omega
  · have hr : sumRange N (fun i => if (b : Int) - (a : Int) = (c : Int) - (b : Int) then bInt (P0 i) + bInt (P3 i) else bInt (P1 i) + bInt (P2 i)) =
        sumRange N (fun i => bInt (P1 i)) + sumRange N (fun i => bInt (P2 i)) := by
      rw [← sumRange_add_fn]; exact sumRange_congr (fun _ _ => ite_eq_right heq)
    have u1 : sumRange N (fun i => bInt (P1 i)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by dsimp only [P1] at h1 h2; omega)
    have u2 : sumRange N (fun i => bInt (P2 i)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by dsimp only [P2] at h1 h2; omega)
    omega

theorem triple_two_completions_unique {i t x1 y1 z1 x2 y2 z2 : Nat}
    (hne : i ≠ t) (hxy1 : x1 < y1) (hyz1 : y1 < z1) (hxy2 : x2 < y2) (hyz2 : y2 < z2)
    (hi1 : is4APTripleWith x1 y1 z1 i = true) (ht1 : is4APTripleWith x1 y1 z1 t = true)
    (hi2 : is4APTripleWith x2 y2 z2 i = true) (ht2 : is4APTripleWith x2 y2 z2 t = true) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  have hchar : ∀ {x y z u v : Nat}, x < y → y < z → u ≠ v →
      is4APTripleWith x y z u = true → is4APTripleWith x y z v = true →
      let lo : Int := if u ≤ v then (u : Int) else (v : Int)
      let hi : Int := if u ≤ v then (v : Int) else (u : Int)
      4 * (x : Int) = 3 * lo + hi ∧ 2 * (y : Int) = lo + hi ∧ 4 * (z : Int) = lo + 3 * hi := by
    intro x y z u v hxy hyz huv hu hv
    have hcase : ∀ w : Nat, is4APTripleWith x y z w = true →
        ((w : Int) = 2 * (x : Int) - (y : Int) ∧ (y : Int) - (x : Int) = (z : Int) - (y : Int)) ∨
        (2 * (w : Int) = (x : Int) + (y : Int) ∧ (y : Int) - (x : Int) = 2 * ((z : Int) - (y : Int))) ∨
        (2 * (w : Int) = (y : Int) + (z : Int) ∧ 2 * ((y : Int) - (x : Int)) = (z : Int) - (y : Int)) ∨
        ((w : Int) = 2 * (z : Int) - (y : Int) ∧ (y : Int) - (x : Int) = (z : Int) - (y : Int)) := by
      intro w hw
      unfold is4APTripleWith at hw
      split at hw
      · simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hw; left; omega
      · split at hw
        · cases hw
        · split at hw
          · simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hw; right; left; omega
          · split at hw
            · cases hw
            · split at hw
              · simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hw; right; right; left; omega
              · split at hw
                · cases hw
                · simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hw; right; right; right; omega
    have cu := hcase u hu
    have cv := hcase v hv
    dsimp only
    by_cases hlt : u ≤ v
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      rcases cu with c1 | c1 | c1 | c1 <;> rcases cv with c2 | c2 | c2 | c2 <;> omega
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      rcases cu with c1 | c1 | c1 | c1 <;> rcases cv with c2 | c2 | c2 | c2 <;> omega
  have c1 := hchar hxy1 hyz1 hne hi1 ht1
  have c2 := hchar hxy2 hyz2 hne hi2 ht2
  omega

def is4APDisjPairs (a b c d : Nat) : Bool :=
  (unionRow3 (.two a b) (.two c d)).length == 4 && has4APList (unionRow3 (.two a b) (.two c d))

theorem is4APList_len4_iff {U : List Nat} (hs : StrictlySorted U) (hlen : U.length = 4) :
    has4APList U = true ↔ ∃ t d : Nat, 0 < d ∧ U = [t, t + d, t + 2 * d, t + 3 * d] := by
  match U with
  | [u0, u1, u2, u3] =>
    obtain ⟨h01, h12, h23, _⟩ := hs
    rw [has4APList_len4 h01 h12 h23]
    simp only [is4AP4, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨e1, e2⟩
      refine ⟨u0, u1 - u0, by omega, ?_⟩
      have a1 : u0 + (u1 - u0) = u1 := by omega
      have a2 : u0 + 2 * (u1 - u0) = u2 := by omega
      have a3 : u0 + 3 * (u1 - u0) = u3 := by omega
      rw [a1, a2, a3]
    · rintro ⟨t, d, hd, h⟩
      cases h; omega
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

theorem sumPairs_is4APDisjPairs_le_6 {N a b : Nat} (hab : a < b) :
    sumPairs N (fun c d => bInt (is4APDisjPairs a b c d = true)) ≤ 6 := by
  let H (p q : Nat) (c d : Nat) : Prop :=
    (b - a) % (q - p) = 0 ∧
    let step := (b - a) / (q - p)
    p * step ≤ a ∧
    let t := a - p * step
    unionRow3 (.two a b) (.two c d) = [t, t + step, t + 2 * step, t + 3 * step]
  have huniq : ∀ p q : Nat, sumPairs N (fun c d => bInt (H p q c d)) ≤ 1 := by
    intro p q
    apply sumPairs_bInt_unique
    intro c1 d1 c2 d2 hcd1 _ hcd2 _ h1 h2
    have heq : unionSorted [a, b] [c1, d1] = unionSorted [a, b] [c2, d2] :=
      h1.2.2.trans h2.2.2.symm
    have hl1 : (unionSorted [a, b] [c1, d1]).length = [a, b].length + [c1, d1].length :=
      congrArg List.length h1.2.2
    have hl2 : (unionSorted [a, b] [c2, d2]).length = [a, b].length + [c2, d2].length :=
      congrArg List.length h2.2.2
    have hlist := unionSorted_cancel_disjoint (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
      (show StrictlySorted [c1, d1] from ⟨hcd1, trivial⟩) (show StrictlySorted [c2, d2] from ⟨hcd2, trivial⟩) hl1 hl2 heq
    cases hlist; exact ⟨rfl, rfl⟩
  have hcov : ∀ c d : Nat, c < d → d < N →
      bInt (is4APDisjPairs a b c d = true) ≤
        bInt (H 0 1 c d) + bInt (H 0 2 c d) + bInt (H 0 3 c d)
        + bInt (H 1 2 c d) + bInt (H 1 3 c d) + bInt (H 2 3 c d) := by
    intro c d hcd _
    by_cases h4 : is4APDisjPairs a b c d = true
    · rw [bInt_pos h4]
      simp only [is4APDisjPairs, Bool.and_eq_true, beq_iff_eq] at h4
      have hss : StrictlySorted (unionRow3 (.two a b) (.two c d)) :=
        strictlySorted_unionSorted ⟨hcd, trivial⟩
      obtain ⟨t, step, hstep, hu⟩ := (is4APList_len4_iff hss h4.1).mp h4.2
      have ha : a = t ∨ a = t + step ∨ a = t + 2 * step ∨ a = t + 3 * step := by
        have hm : memNat a (unionRow3 (.two a b) (.two c d)) = true := by
          unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList]; simp [Row3.mem]
        rw [hu] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
      have hb : b = t ∨ b = t + step ∨ b = t + 2 * step ∨ b = t + 3 * step := by
        have hm : memNat b (unionRow3 (.two a b) (.two c d)) = true := by
          unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList]; simp [Row3.mem]
        rw [hu] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
      have hmk : ∀ p q : Nat, p < q → a = t + p * step → b = t + q * step → H p q c d := by
        intro p q hpq hae hbe
        have hd_eq : (b - a) = (q - p) * step := by
          have : b - a = q * step - p * step := by omega
          rw [this, ← Nat.sub_mul]
        have hmod : (b - a) % (q - p) = 0 := by rw [hd_eq, Nat.mul_mod_right]
        have hdiv : (b - a) / (q - p) = step := by rw [hd_eq, Nat.mul_div_right step (by omega)]
        dsimp only [H]
        refine ⟨hmod, ?_, ?_⟩
        · rw [hdiv]; omega
        · rw [hdiv]; have ht : a - p * step = t := by omega
          rw [ht]; exact hu
      have n1 := bInt_nonneg (H 0 1 c d); have n2 := bInt_nonneg (H 0 2 c d)
      have n3 := bInt_nonneg (H 0 3 c d); have n4 := bInt_nonneg (H 1 2 c d)
      have n5 := bInt_nonneg (H 1 3 c d); have n6 := bInt_nonneg (H 2 3 c d)
      rcases ha with ha0 | ha1 | ha2 | ha3 <;> rcases hb with hb0 | hb1 | hb2 | hb3
      all_goals try omega
      · rw [bInt_pos (hmk 0 1 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 2 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 2 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 2 3 (by omega) (by omega) (by omega))]; omega
    · rw [bInt_neg h4]
      have n1 := bInt_nonneg (H 0 1 c d); have n2 := bInt_nonneg (H 0 2 c d)
      have n3 := bInt_nonneg (H 0 3 c d); have n4 := bInt_nonneg (H 1 2 c d)
      have n5 := bInt_nonneg (H 1 3 c d); have n6 := bInt_nonneg (H 2 3 c d)
      omega
  have hs := sumPairs_le hcov
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at hs
  have u1 := huniq 0 1; have u2 := huniq 0 2; have u3 := huniq 0 3
  have u4 := huniq 1 2; have u5 := huniq 1 3; have u6 := huniq 2 3
  omega

def is5APList : List Nat → Bool
  | [u0, u1, u2, u3, u4] => is5AP5 u0 u1 u2 u3 u4
  | _ => false

theorem is5APList_iff {U : List Nat} (hs : StrictlySorted U) :
    is5APList U = true ↔
    ∃ x d : Nat, 0 < d ∧ U = [x, x + d, x + 2 * d, x + 3 * d, x + 4 * d] := by
  match U with
  | [u0, u1, u2, u3, u4] =>
    obtain ⟨h01, h12, h23, h34, _⟩ := hs
    simp only [is5APList, is5AP5, is4AP4, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨⟨e1, e2⟩, ⟨_, e4⟩⟩
      refine ⟨u0, u1 - u0, by omega, ?_⟩
      have a1 : u0 + (u1 - u0) = u1 := by omega
      have a2 : u0 + 2 * (u1 - u0) = u2 := by omega
      have a3 : u0 + 3 * (u1 - u0) = u3 := by omega
      have a4 : u0 + 4 * (u1 - u0) = u4 := by omega
      rw [a1, a2, a3, a4]
    · rintro ⟨x, d, hd, h⟩
      cases h; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [is5APList]

theorem sumTriples_is5AP_from_pair_le_10 {N a b : Nat} (hab : a < b) :
    sumTriples N (fun x y z => bInt (is5APList (unionRow3 (.two a b) (.three x y z)) = true)) ≤ 10 := by
  let H (p q : Nat) (x y z : Nat) : Prop :=
    (b - a) % (q - p) = 0 ∧
    let d := (b - a) / (q - p)
    p * d ≤ a ∧
    let t := a - p * d
    unionRow3 (.two a b) (.three x y z) = [t, t + d, t + 2 * d, t + 3 * d, t + 4 * d]
  have huniq : ∀ p q : Nat, sumTriples N (fun x y z => bInt (H p q x y z)) ≤ 1 := by
    intro p q
    apply sumTriples_bInt_unique
    intro x1 y1 z1 x2 y2 z2 hxy1 hyz1 _ hxy2 hyz2 _ h1 h2
    have heq : unionSorted [a, b] [x1, y1, z1] = unionSorted [a, b] [x2, y2, z2] :=
      h1.2.2.trans h2.2.2.symm
    have hl1 : (unionSorted [a, b] [x1, y1, z1]).length = [a, b].length + [x1, y1, z1].length :=
      congrArg List.length h1.2.2
    have hl2 : (unionSorted [a, b] [x2, y2, z2]).length = [a, b].length + [x2, y2, z2].length :=
      congrArg List.length h2.2.2
    have hlist := unionSorted_cancel_disjoint (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
      (show StrictlySorted [x1, y1, z1] from ⟨hxy1, hyz1, trivial⟩) (show StrictlySorted [x2, y2, z2] from ⟨hxy2, hyz2, trivial⟩) hl1 hl2 heq
    cases hlist; exact ⟨rfl, rfl, rfl⟩
  have hcov : ∀ x y z : Nat, x < y → y < z → z < N →
      bInt (is5APList (unionRow3 (.two a b) (.three x y z)) = true) ≤
        bInt (H 0 1 x y z) + bInt (H 0 2 x y z) + bInt (H 0 3 x y z) + bInt (H 0 4 x y z) + bInt (H 1 2 x y z)
        + bInt (H 1 3 x y z) + bInt (H 1 4 x y z) + bInt (H 2 3 x y z) + bInt (H 2 4 x y z) + bInt (H 3 4 x y z) := by
    intro x y z hxy hyz _
    by_cases h5 : is5APList (unionRow3 (.two a b) (.three x y z)) = true
    · rw [bInt_pos h5]
      have hss : StrictlySorted (unionRow3 (.two a b) (.three x y z)) :=
        strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
      obtain ⟨t, d, hd, hu⟩ := (is5APList_iff hss).mp h5
      have ha : a = t ∨ a = t + d ∨ a = t + 2 * d ∨ a = t + 3 * d ∨ a = t + 4 * d := by
        have hm : memNat a (unionRow3 (.two a b) (.three x y z)) = true := by
          unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList]; simp [Row3.mem]
        rw [hu] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
      have hb : b = t ∨ b = t + d ∨ b = t + 2 * d ∨ b = t + 3 * d ∨ b = t + 4 * d := by
        have hm : memNat b (unionRow3 (.two a b) (.three x y z)) = true := by
          unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList]; simp [Row3.mem]
        rw [hu] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
      have hmk : ∀ p q : Nat, p < q → a = t + p * d → b = t + q * d → H p q x y z := by
        intro p q hpq hae hbe
        have hd_eq : (b - a) = (q - p) * d := by
          have : b - a = q * d - p * d := by omega
          rw [this, ← Nat.sub_mul]
        have hmod : (b - a) % (q - p) = 0 := by rw [hd_eq, Nat.mul_mod_right]
        have hdiv : (b - a) / (q - p) = d := by rw [hd_eq, Nat.mul_div_right d (by omega)]
        dsimp only [H]
        refine ⟨hmod, ?_, ?_⟩
        · rw [hdiv]; omega
        · rw [hdiv]; have ht : a - p * d = t := by omega
          rw [ht]; exact hu
      have n1 := bInt_nonneg (H 0 1 x y z); have n2 := bInt_nonneg (H 0 2 x y z)
      have n3 := bInt_nonneg (H 0 3 x y z); have n4 := bInt_nonneg (H 0 4 x y z)
      have n5 := bInt_nonneg (H 1 2 x y z); have n6 := bInt_nonneg (H 1 3 x y z)
      have n7 := bInt_nonneg (H 1 4 x y z); have n8 := bInt_nonneg (H 2 3 x y z)
      have n9 := bInt_nonneg (H 2 4 x y z); have n10 := bInt_nonneg (H 3 4 x y z)
      rcases ha with ha0 | ha1 | ha2 | ha3 | ha4 <;> rcases hb with hb0 | hb1 | hb2 | hb3 | hb4
      all_goals try omega
      · rw [bInt_pos (hmk 0 1 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 2 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 4 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 2 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 4 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 2 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 2 4 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 3 4 (by omega) (by omega) (by omega))]; omega
    · rw [bInt_neg h5]
      have n1 := bInt_nonneg (H 0 1 x y z); have n2 := bInt_nonneg (H 0 2 x y z)
      have n3 := bInt_nonneg (H 0 3 x y z); have n4 := bInt_nonneg (H 0 4 x y z)
      have n5 := bInt_nonneg (H 1 2 x y z); have n6 := bInt_nonneg (H 1 3 x y z)
      have n7 := bInt_nonneg (H 1 4 x y z); have n8 := bInt_nonneg (H 2 3 x y z)
      have n9 := bInt_nonneg (H 2 4 x y z); have n10 := bInt_nonneg (H 3 4 x y z)
      omega
  have hs := sumTriples_le hcov
  rw [sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn,
      sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn] at hs
  have u1 := huniq 0 1; have u2 := huniq 0 2; have u3 := huniq 0 3; have u4 := huniq 0 4
  have u5 := huniq 1 2; have u6 := huniq 1 3; have u7 := huniq 1 4
  have u8 := huniq 2 3; have u9 := huniq 2 4; have u10 := huniq 3 4
  omega

theorem sumPairs_is5AP_from_triple_le_10 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumPairs N (fun u v => bInt (is5APList (unionRow3 (.two u v) (.three a b c)) = true)) ≤ 10 := by
  let H (p q : Nat) (u v : Nat) : Prop :=
    (b - a) % (q - p) = 0 ∧
    let d := (b - a) / (q - p)
    p * d ≤ a ∧
    let t := a - p * d
    unionRow3 (.two u v) (.three a b c) = [t, t + d, t + 2 * d, t + 3 * d, t + 4 * d]
  have huniq : ∀ p q : Nat, sumPairs N (fun u v => bInt (H p q u v)) ≤ 1 := by
    intro p q
    apply sumPairs_bInt_unique
    intro u1 v1 u2 v2 huv1 _ huv2 _ h1 h2
    have sym1 : unionSorted [a, b, c] [u1, v1] = unionSorted [u1, v1] [a, b, c] :=
      strictlySorted_ext (strictlySorted_unionSorted ⟨huv1, trivial⟩) (strictlySorted_unionSorted ⟨hab, hbc, trivial⟩)
        (fun z => by rw [memNat_unionSorted, memNat_unionSorted, Bool.or_comm])
    have sym2 : unionSorted [a, b, c] [u2, v2] = unionSorted [u2, v2] [a, b, c] :=
      strictlySorted_ext (strictlySorted_unionSorted ⟨huv2, trivial⟩) (strictlySorted_unionSorted ⟨hab, hbc, trivial⟩)
        (fun z => by rw [memNat_unionSorted, memNat_unionSorted, Bool.or_comm])
    have heq : unionSorted [a, b, c] [u1, v1] = unionSorted [a, b, c] [u2, v2] :=
      sym1.trans (h1.2.2.trans (h2.2.2.symm.trans sym2.symm))
    have hl1 : (unionSorted [a, b, c] [u1, v1]).length = [a, b, c].length + [u1, v1].length := by
      rw [sym1]; exact congrArg List.length h1.2.2
    have hl2 : (unionSorted [a, b, c] [u2, v2]).length = [a, b, c].length + [u2, v2].length := by
      rw [sym2]; exact congrArg List.length h2.2.2
    have hlist := unionSorted_cancel_disjoint (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
      (show StrictlySorted [u1, v1] from ⟨huv1, trivial⟩) (show StrictlySorted [u2, v2] from ⟨huv2, trivial⟩) hl1 hl2 heq
    cases hlist; exact ⟨rfl, rfl⟩
  have hcov : ∀ u v : Nat, u < v → v < N →
      bInt (is5APList (unionRow3 (.two u v) (.three a b c)) = true) ≤
        bInt (H 0 1 u v) + bInt (H 0 2 u v) + bInt (H 0 3 u v) + bInt (H 0 4 u v) + bInt (H 1 2 u v)
        + bInt (H 1 3 u v) + bInt (H 1 4 u v) + bInt (H 2 3 u v) + bInt (H 2 4 u v) + bInt (H 3 4 u v) := by
    intro u v huv _
    by_cases h5 : is5APList (unionRow3 (.two u v) (.three a b c)) = true
    · rw [bInt_pos h5]
      have hss : StrictlySorted (unionRow3 (.two u v) (.three a b c)) :=
        strictlySorted_unionSorted ⟨hab, hbc, trivial⟩
      obtain ⟨t, d, hd, hu⟩ := (is5APList_iff hss).mp h5
      have ha : a = t ∨ a = t + d ∨ a = t + 2 * d ∨ a = t + 3 * d ∨ a = t + 4 * d := by
        have hm : memNat a (unionRow3 (.two u v) (.three a b c)) = true := by
          unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList]; simp [Row3.mem]
        rw [hu] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
      have hb : b = t ∨ b = t + d ∨ b = t + 2 * d ∨ b = t + 3 * d ∨ b = t + 4 * d := by
        have hm : memNat b (unionRow3 (.two u v) (.three a b c)) = true := by
          unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList]; simp [Row3.mem]
        rw [hu] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
      have hmk : ∀ p q : Nat, p < q → a = t + p * d → b = t + q * d → H p q u v := by
        intro p q hpq hae hbe
        have hd_eq : (b - a) = (q - p) * d := by
          have : b - a = q * d - p * d := by omega
          rw [this, ← Nat.sub_mul]
        have hmod : (b - a) % (q - p) = 0 := by rw [hd_eq, Nat.mul_mod_right]
        have hdiv : (b - a) / (q - p) = d := by rw [hd_eq, Nat.mul_div_right d (by omega)]
        dsimp only [H]
        refine ⟨hmod, ?_, ?_⟩
        · rw [hdiv]; omega
        · rw [hdiv]; have ht : a - p * d = t := by omega
          rw [ht]; exact hu
      have n1 := bInt_nonneg (H 0 1 u v); have n2 := bInt_nonneg (H 0 2 u v)
      have n3 := bInt_nonneg (H 0 3 u v); have n4 := bInt_nonneg (H 0 4 u v)
      have n5 := bInt_nonneg (H 1 2 u v); have n6 := bInt_nonneg (H 1 3 u v)
      have n7 := bInt_nonneg (H 1 4 u v); have n8 := bInt_nonneg (H 2 3 u v)
      have n9 := bInt_nonneg (H 2 4 u v); have n10 := bInt_nonneg (H 3 4 u v)
      rcases ha with ha0 | ha1 | ha2 | ha3 | ha4 <;> rcases hb with hb0 | hb1 | hb2 | hb3 | hb4
      all_goals try omega
      · rw [bInt_pos (hmk 0 1 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 2 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 0 4 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 2 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 1 4 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 2 3 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 2 4 (by omega) (by omega) (by omega))]; omega
      · rw [bInt_pos (hmk 3 4 (by omega) (by omega) (by omega))]; omega
    · rw [bInt_neg h5]
      have n1 := bInt_nonneg (H 0 1 u v); have n2 := bInt_nonneg (H 0 2 u v)
      have n3 := bInt_nonneg (H 0 3 u v); have n4 := bInt_nonneg (H 0 4 u v)
      have n5 := bInt_nonneg (H 1 2 u v); have n6 := bInt_nonneg (H 1 3 u v)
      have n7 := bInt_nonneg (H 1 4 u v); have n8 := bInt_nonneg (H 2 3 u v)
      have n9 := bInt_nonneg (H 2 4 u v); have n10 := bInt_nonneg (H 3 4 u v)
      omega
  have hs := sumPairs_le hcov
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
      sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at hs
  have u1 := huniq 0 1; have u2 := huniq 0 2; have u3 := huniq 0 3; have u4 := huniq 0 4
  have u5 := huniq 1 2; have u6 := huniq 1 3; have u7 := huniq 1 4
  have u8 := huniq 2 3; have u9 := huniq 2 4; have u10 := huniq 3 4
  omega

end Lasserre3H4
