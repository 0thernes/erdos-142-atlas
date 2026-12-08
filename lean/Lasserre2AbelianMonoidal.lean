-- SPDX-License-Identifier: Apache-2.0
import Lasserre2Cert
import Lasserre2CapSetBarrier
import Lasserre2LocalizingCapSet

/-!
# Monoidal Full-Localizing Order-2 Lasserre Engine on Odd Finite Abelian Groups

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 formalization of:
1. Universal odd-order finite abelian group structure `OddAbelian` (and coprime-6 subclass
   `Coprime6Abelian`), concrete constructors (`f3Group`, `zModOdd`, `zModCoprime6`, `prodOdd`,
   `prodCoprime6`, `powCoprime6`), and canonical `Supp4` projection algebra (`projSupp4`).
2. Literal full-localizing Order-2 nonnegative Lasserre feasibility `FeasibleL2LocPlus` on
   the 3-AP hypergraph `H_3(G)` of any `OddAbelian` group `G` (global moment PSD `M_2 ⪰ 0`,
   nonnegative moments `μ ≥ 0`, exact 3-AP ideal vanishing, AND every Order-1 3-AP localizing
   matrix `M_1((2 - x_a - x_b - x_c) μ) ⪰ 0`) + literal soundness `indicator_feasibleL2LocPlus`.
3. Constructive finite Sum-of-Squares certificates `HasSoS2`, `HasSoS1`, and `FeasibleL2LocSoS`,
   closed under addition, pullback, Kronecker product (`HasSoS2_mul`, `HasSoS1_mul`),
   single-variable localizing restriction `M_1(x_u μ)` and `M_1((1 - x_u) μ)`, polarization
   (`HasSoS1_of_quad_eq`), and diagonally-dominant AM-GM lifting (`HasSoS2_diag_dom`).
4. **Monoidal Direct-Product Closure Theorem (`tensor_feasibleL2LocSoS`)**:
   If `G_1` and `G_2` admit `FeasibleL2LocSoS` certificates at denominators `D_1, D_2`, then
   `G_1 × G_2` admits `FeasibleL2LocSoS` at denominator `D_1 * D_2` with multiplicative objective
   `sumObj(μ_1 ⊗ μ_2) = sumObj(μ_1) * sumObj(μ_2)`.
5. **Building Block A (`f3_feasibleL2LocSoS`)**: wraps `muCap n` (`D = 162`, density `1/3`)
   on `F_3^n` into `FeasibleL2LocSoS (f3Group n) 162 (muCap n)` for every `n : Nat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2AbelianMonoidal

open Lasserre2Cert Lasserre2CapSetBarrier Lasserre2LocalizingCapSet

/-! ## Section 1. Canonical `Supp4` Membership, Sorting, and Projection Algebra -/

def _root_.Lasserre2Cert.Supp4.mem (x : Nat) : Supp4 → Prop
  | .s0 => False
  | .s1 a => x = a
  | .s2 a b => x = a ∨ x = b
  | .s3 a b c => x = a ∨ x = b ∨ x = c
  | .s4 a b c d => x = a ∨ x = b ∨ x = c ∨ x = d

def _root_.Lasserre2Cert.Supp4.sorted : Supp4 → Prop
  | .s0 => True
  | .s1 _ => True
  | .s2 a b => a < b
  | .s3 a b c => a < b ∧ b < c
  | .s4 a b c d => a < b ∧ b < c ∧ c < d

def _root_.Lasserre2Cert.Supp4.size : Supp4 → Nat
  | .s0 => 0
  | .s1 _ => 1
  | .s2 _ _ => 2
  | .s3 _ _ _ => 3
  | .s4 _ _ _ _ => 4

theorem _root_.Lasserre2Cert.Supp4.insert_sorted {x : Nat} {S : Supp4} (hs : S.sorted) : (S.insert x).sorted := by
  cases S with
  | s0 => trivial
  | s1 a =>
    unfold Supp4.insert; dsimp only
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]; exact h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x = a
      · simp only [h2, ↓reduceIte]; trivial
      · simp only [h2, ↓reduceIte]; show a < x; omega
  | s2 a b =>
    dsimp only [Supp4.sorted] at hs
    unfold Supp4.insert; dsimp only
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]; exact ⟨h1, hs⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x = a
      · simp only [h2, ↓reduceIte]; exact hs
      · simp only [h2, ↓reduceIte]
        by_cases h3 : x < b
        · simp only [h3, ↓reduceIte]; exact ⟨by omega, h3⟩
        · simp only [h3, ↓reduceIte]
          by_cases h4 : x = b
          · simp only [h4, ↓reduceIte]; exact hs
          · simp only [h4, ↓reduceIte]; exact ⟨hs, by omega⟩
  | s3 a b c =>
    dsimp only [Supp4.sorted] at hs
    unfold Supp4.insert; dsimp only
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]; exact ⟨h1, hs.1, hs.2⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x = a
      · simp only [h2, ↓reduceIte]; exact hs
      · simp only [h2, ↓reduceIte]
        by_cases h3 : x < b
        · simp only [h3, ↓reduceIte]; exact ⟨by omega, h3, hs.2⟩
        · simp only [h3, ↓reduceIte]
          by_cases h4 : x = b
          · simp only [h4, ↓reduceIte]; exact hs
          · simp only [h4, ↓reduceIte]
            by_cases h5 : x < c
            · simp only [h5, ↓reduceIte]; exact ⟨hs.1, by omega, h5⟩
            · simp only [h5, ↓reduceIte]
              by_cases h6 : x = c
              · simp only [h6, ↓reduceIte]; exact hs
              · simp only [h6, ↓reduceIte]; exact ⟨hs.1, hs.2, by omega⟩
  | s4 a b c d => exact hs

theorem _root_.Lasserre2Cert.Supp4.mem_insert {x z : Nat} {S : Supp4} (hsz : S.size ≤ 3) :
    (S.insert x).mem z ↔ z = x ∨ S.mem z := by
  cases S with
  | s0 => simp [Supp4.insert, Supp4.mem]
  | s1 a =>
    unfold Supp4.insert
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte, Supp4.mem]
    · by_cases h2 : x = a
      · subst h2; simp only [h1, ↓reduceIte, Supp4.mem]; exact ⟨Or.inr, fun h => h.elim id id⟩
      · simp only [h1, h2, ↓reduceIte, Supp4.mem]; exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  | s2 a b =>
    unfold Supp4.insert
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte, Supp4.mem]
    · by_cases h2 : x = a
      · subst h2; simp only [h1, ↓reduceIte, Supp4.mem]
        exact ⟨Or.inr, fun h => h.elim Or.inl id⟩
      · by_cases h3 : x < b
        · simp only [h1, h2, h3, ↓reduceIte, Supp4.mem]
          constructor
          · rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)
        · by_cases h4 : x = b
          · subst h4; simp only [h1, h2, h3, ↓reduceIte, Supp4.mem]
            exact ⟨Or.inr, fun h => h.elim Or.inr id⟩
          · simp only [h1, h2, h3, h4, ↓reduceIte, Supp4.mem]
            constructor
            · rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl
            · rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  | s3 a b c =>
    unfold Supp4.insert
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte, Supp4.mem]
    · by_cases h2 : x = a
      · subst h2; simp only [h1, ↓reduceIte, Supp4.mem]
        exact ⟨Or.inr, fun h => h.elim Or.inl id⟩
      · by_cases h3 : x < b
        · simp only [h1, h2, h3, ↓reduceIte, Supp4.mem]
          constructor
          · rintro (rfl | rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
        · by_cases h4 : x = b
          · subst h4; simp only [h1, h2, h3, ↓reduceIte, Supp4.mem]
            exact ⟨Or.inr, fun h => h.elim (fun e => Or.inr (Or.inl e)) id⟩
          · by_cases h5 : x < c
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Supp4.mem]
              constructor
              · rintro (rfl | rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))
              · rintro (rfl | rfl | rfl | rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
            · by_cases h6 : x = c
              · subst h6; simp only [h1, h2, h3, h4, h5, ↓reduceIte, Supp4.mem]
                exact ⟨Or.inr, fun h => h.elim (fun e => Or.inr (Or.inr e)) id⟩
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Supp4.mem]
                constructor
                · rintro (rfl | rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl
                · rintro (rfl | rfl | rfl | rfl); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
  | s4 _ _ _ _ => simp [Supp4.size] at hsz

theorem _root_.Lasserre2Cert.Supp4.insert_size_le {x : Nat} {S : Supp4} : (S.insert x).size ≤ S.size + 1 := by
  cases S with
  | s0 => simp [Supp4.insert, Supp4.size]
  | s1 a => unfold Supp4.insert; dsimp only; split <;> (try split) <;> simp [Supp4.size]
  | s2 a b => unfold Supp4.insert; dsimp only; split <;> (try split) <;> (try split) <;> (try split) <;> simp [Supp4.size]
  | s3 a b c => unfold Supp4.insert; dsimp only; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp [Supp4.size]
  | s4 a b c d => simp [Supp4.insert, Supp4.size]

theorem _root_.Lasserre2Cert.Supp4.eq_of_mem_iff {S1 S2 : Supp4} (h1 : S1.sorted) (h2 : S2.sorted)
    (heq : ∀ z, S1.mem z ↔ S2.mem z) : S1 = S2 := by
  cases S1 with
  | s0 =>
    cases S2 with
    | s0 => rfl
    | s1 a => exfalso; exact (heq a).mpr rfl
    | s2 a _ => exfalso; exact (heq a).mpr (Or.inl rfl)
    | s3 a _ _ => exfalso; exact (heq a).mpr (Or.inl rfl)
    | s4 a _ _ _ => exfalso; exact (heq a).mpr (Or.inl rfl)
  | s1 a =>
    cases S2 with
    | s0 => exfalso; exact (heq a).mp rfl
    | s1 x => have := (heq a).mp rfl; subst this; rfl
    | s2 x y =>
      dsimp only [Supp4.sorted] at h2
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr rfl)
      dsimp only [Supp4.mem] at hx hy; omega
    | s3 x y _ =>
      dsimp only [Supp4.sorted] at h2
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      dsimp only [Supp4.mem] at hx hy; omega
    | s4 x y _ _ =>
      dsimp only [Supp4.sorted] at h2
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      dsimp only [Supp4.mem] at hx hy; omega
  | s2 a b =>
    dsimp only [Supp4.sorted] at h1
    cases S2 with
    | s0 => exfalso; exact (heq a).mp (Or.inl rfl)
    | s1 x =>
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr rfl)
      dsimp only [Supp4.mem] at ha hb; omega
    | s2 x y =>
      dsimp only [Supp4.sorted] at h2
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr rfl)
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr rfl)
      dsimp only [Supp4.mem] at ha hb hx hy
      have : a = x := by omega
      have : b = y := by omega
      subst_vars; rfl
    | s3 x y z =>
      dsimp only [Supp4.sorted] at h2
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      have hz := (heq z).mpr (Or.inr (Or.inr rfl))
      dsimp only [Supp4.mem] at hx hy hz; omega
    | s4 x y z _ =>
      dsimp only [Supp4.sorted] at h2
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      have hz := (heq z).mpr (Or.inr (Or.inr (Or.inl rfl)))
      dsimp only [Supp4.mem] at hx hy hz; omega
  | s3 a b c =>
    dsimp only [Supp4.sorted] at h1
    cases S2 with
    | s0 => exfalso; exact (heq a).mp (Or.inl rfl)
    | s1 x =>
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      dsimp only [Supp4.mem] at ha hb; omega
    | s2 x y =>
      dsimp only [Supp4.sorted] at h2
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      have hc := (heq c).mp (Or.inr (Or.inr rfl))
      dsimp only [Supp4.mem] at ha hb hc; omega
    | s3 x y z =>
      dsimp only [Supp4.sorted] at h2
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      have hc := (heq c).mp (Or.inr (Or.inr rfl))
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      have hz := (heq z).mpr (Or.inr (Or.inr rfl))
      dsimp only [Supp4.mem] at ha hb hc hx hy hz
      have : a = x := by omega
      have : b = y := by omega
      have : c = z := by omega
      subst_vars; rfl
    | s4 x y z w =>
      dsimp only [Supp4.sorted] at h2
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      have hz := (heq z).mpr (Or.inr (Or.inr (Or.inl rfl))); have hw := (heq w).mpr (Or.inr (Or.inr (Or.inr rfl)))
      dsimp only [Supp4.mem] at hx hy hz hw; omega
  | s4 a b c d =>
    dsimp only [Supp4.sorted] at h1
    cases S2 with
    | s0 => exfalso; exact (heq a).mp (Or.inl rfl)
    | s1 x =>
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      dsimp only [Supp4.mem] at ha hb; omega
    | s2 x y =>
      dsimp only [Supp4.sorted] at h2
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      have hc := (heq c).mp (Or.inr (Or.inr (Or.inl rfl)))
      dsimp only [Supp4.mem] at ha hb hc; omega
    | s3 x y z =>
      dsimp only [Supp4.sorted] at h2
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      have hc := (heq c).mp (Or.inr (Or.inr (Or.inl rfl))); have hd := (heq d).mp (Or.inr (Or.inr (Or.inr rfl)))
      dsimp only [Supp4.mem] at ha hb hc hd; omega
    | s4 x y z w =>
      dsimp only [Supp4.sorted] at h2
      have ha := (heq a).mp (Or.inl rfl); have hb := (heq b).mp (Or.inr (Or.inl rfl))
      have hc := (heq c).mp (Or.inr (Or.inr (Or.inl rfl))); have hd := (heq d).mp (Or.inr (Or.inr (Or.inr rfl)))
      have hx := (heq x).mpr (Or.inl rfl); have hy := (heq y).mpr (Or.inr (Or.inl rfl))
      have hz := (heq z).mpr (Or.inr (Or.inr (Or.inl rfl))); have hw := (heq w).mpr (Or.inr (Or.inr (Or.inr rfl)))
      dsimp only [Supp4.mem] at ha hb hc hd hx hy hz hw
      have : a = x := by omega
      have : b = y := by omega
      have : c = z := by omega
      have : d = w := by omega
      subst_vars; rfl

def _root_.Lasserre2Cert.Row2.mem (x : Nat) : Row2 → Prop
  | .empty => False
  | .one a => x = a
  | .two a b => x = a ∨ x = b

def _root_.Lasserre2LocalizingCapSet.Row1.toRow2 : Row1 → Row2
  | .empty => .empty
  | .one i => .one i

def _root_.Lasserre2LocalizingCapSet.Row1.mem (x : Nat) : Row1 → Prop
  | .empty => False
  | .one a => x = a

theorem ofRow2_sorted {N : Nat} {I : Row2} (hI : I.valid N) : (Supp4.ofRow2 I).sorted := by
  cases I with
  | empty => trivial
  | one _ => trivial
  | two a b => exact hI.1

theorem ofRow2_size_le_2 (I : Row2) : (Supp4.ofRow2 I).size ≤ 2 := by
  cases I <;> simp [Supp4.ofRow2, Supp4.size]

theorem mem_ofRow2 (x : Nat) (I : Row2) : (Supp4.ofRow2 I).mem x ↔ I.mem x := by
  cases I <;> rfl

theorem unionRow2_sorted {N : Nat} {I : Row2} (hI : I.valid N) (J : Row2) :
    (unionRow2 I J).sorted := by
  cases J with
  | empty => exact ofRow2_sorted hI
  | one j => exact Supp4.insert_sorted (ofRow2_sorted hI)
  | two j1 j2 => exact Supp4.insert_sorted (Supp4.insert_sorted (ofRow2_sorted hI))

theorem mem_unionRow2 (x : Nat) (I J : Row2) :
    (unionRow2 I J).mem x ↔ I.mem x ∨ J.mem x := by
  cases J with
  | empty => simp [unionRow2, mem_ofRow2, Row2.mem]
  | one j =>
    unfold unionRow2
    rw [Supp4.mem_insert (Nat.le_trans (ofRow2_size_le_2 I) (by decide)), mem_ofRow2]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  | two j1 j2 =>
    unfold unionRow2
    have hsz1 : (Supp4.insert j1 (Supp4.ofRow2 I)).size ≤ 3 :=
      Nat.le_trans Supp4.insert_size_le (Nat.add_le_add_right (ofRow2_size_le_2 I) 1)
    rw [Supp4.mem_insert hsz1,
        Supp4.mem_insert (Nat.le_trans (ofRow2_size_le_2 I) (by decide)), mem_ofRow2]
    simp only [Row2.mem]
    constructor
    · rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h
    · rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h

theorem unionRow2_comm_valid {N : Nat} {I J : Row2} (hI : I.valid N) (hJ : J.valid N) :
    unionRow2 I J = unionRow2 J I :=
  Supp4.eq_of_mem_iff (unionRow2_sorted hI J) (unionRow2_sorted hJ I) (fun z => by
    rw [mem_unionRow2, mem_unionRow2]; exact or_comm)

theorem unionRow1ToRow2_valid {N : Nat} {I J : Row1} (hI : I.valid N) (hJ : J.valid N) :
    (unionRow1ToRow2 I J).valid N := by
  cases I with
  | empty =>
    cases J with
    | empty => trivial
    | one j => exact hJ
  | one i =>
    cases J with
    | empty => exact hI
    | one j =>
      unfold unionRow1ToRow2; dsimp only
      by_cases he : i = j
      · simp only [he, ↓reduceIte]; exact hJ
      · simp only [he, ↓reduceIte]
        by_cases hlt : i < j
        · simp only [hlt, ↓reduceIte]; exact ⟨hlt, hJ⟩
        · simp only [hlt, ↓reduceIte]; exact ⟨by omega, hI⟩

theorem mem_unionRow1ToRow2 (x : Nat) (I J : Row1) :
    (unionRow1ToRow2 I J).mem x ↔ I.mem x ∨ J.mem x := by
  cases I with
  | empty => cases J <;> simp [unionRow1ToRow2, Row1.mem, Row2.mem]
  | one i =>
    cases J with
    | empty => simp [unionRow1ToRow2, Row1.mem, Row2.mem]
    | one j =>
      unfold unionRow1ToRow2
      by_cases he : i = j
      · subst he; simp [Row1.mem, Row2.mem]
      · by_cases hlt : i < j
        · simp [he, hlt, Row1.mem, Row2.mem]
        · simp only [he, hlt, ↓reduceIte, Row1.mem, Row2.mem]; exact or_comm

theorem unionRow2_row1_eq {N : Nat} {I J : Row1} (hI : I.valid N) (hJ : J.valid N) :
    unionRow2 (unionRow1ToRow2 I J) .empty = unionRow2 I.toRow2 J.toRow2 :=
  Supp4.eq_of_mem_iff
    (unionRow2_sorted (unionRow1ToRow2_valid hI hJ) .empty)
    (unionRow2_sorted (by cases I <;> exact hI) J.toRow2)
    (fun z => by
      rw [mem_unionRow2, mem_unionRow2, mem_unionRow1ToRow2]
      have h1 : I.toRow2.mem z ↔ I.mem z := by cases I <;> rfl
      have h2 : J.toRow2.mem z ↔ J.mem z := by cases J <;> rfl
      rw [h1, h2]; simp [Row2.mem])

theorem unionRow2_row1_insert {N : Nat} {I J : Row1} {a : Nat}
    (hI : I.valid N) (hJ : J.valid N) (ha : a < N) :
    unionRow2 (unionRow1ToRow2 I J) (.one a) =
    unionRow2 (unionRow1ToRow2 I (.one a)) (unionRow1ToRow2 J (.one a)) :=
  Supp4.eq_of_mem_iff
    (unionRow2_sorted (unionRow1ToRow2_valid hI hJ) (.one a))
    (unionRow2_sorted (unionRow1ToRow2_valid hI (show Row1.valid N (.one a) from ha)) (unionRow1ToRow2 J (.one a)))
    (fun z => by
      rw [mem_unionRow2, mem_unionRow2, mem_unionRow1ToRow2, mem_unionRow1ToRow2, mem_unionRow1ToRow2]
      change (I.mem z ∨ J.mem z) ∨ z = a ↔ (I.mem z ∨ z = a) ∨ (J.mem z ∨ z = a)
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)

theorem unionRow2_row1_insert_left {N : Nat} {I J : Row1} {a : Nat}
    (hI : I.valid N) (hJ : J.valid N) (ha : a < N) :
    unionRow2 (unionRow1ToRow2 I J) (.one a) =
    unionRow2 (unionRow1ToRow2 I (.one a)) J.toRow2 :=
  Supp4.eq_of_mem_iff
    (unionRow2_sorted (unionRow1ToRow2_valid hI hJ) (.one a))
    (unionRow2_sorted (unionRow1ToRow2_valid hI (show Row1.valid N (.one a) from ha)) J.toRow2)
    (fun z => by
      have h2 : J.toRow2.mem z ↔ J.mem z := by cases J <;> rfl
      rw [mem_unionRow2, mem_unionRow2, mem_unionRow1ToRow2, mem_unionRow1ToRow2, h2]
      change (I.mem z ∨ J.mem z) ∨ z = a ↔ (I.mem z ∨ z = a) ∨ J.mem z
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h))

theorem unionRow2_row1_insert_right {N : Nat} {I J : Row1} {a : Nat}
    (hI : I.valid N) (hJ : J.valid N) (_ha : a < N) :
    unionRow2 (unionRow1ToRow2 I J) (.one a) =
    unionRow2 I.toRow2 (unionRow1ToRow2 J (.one a)) :=
  Supp4.eq_of_mem_iff
    (unionRow2_sorted (unionRow1ToRow2_valid hI hJ) (.one a))
    (unionRow2_sorted (by cases I <;> exact hI) (unionRow1ToRow2 J (.one a)))
    (fun z => by
      have h1 : I.toRow2.mem z ↔ I.mem z := by cases I <;> rfl
      rw [mem_unionRow2, mem_unionRow2, mem_unionRow1ToRow2, mem_unionRow1ToRow2, h1]
      change (I.mem z ∨ J.mem z) ∨ z = a ↔ I.mem z ∨ (J.mem z ∨ z = a)
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)

/-- Image projection of `Row1`, `Row2`, and `Supp4` along any map `π : Nat → Nat`. -/
def projRow1 (π : Nat → Nat) : Row1 → Row1
  | .empty => .empty
  | .one i => .one (π i)

def projRow2 (π : Nat → Nat) : Row2 → Row2
  | .empty => .empty
  | .one i => .one (π i)
  | .two i j =>
      let a := π i; let b := π j
      if a = b then .one a else if a < b then .two a b else .two b a

def projSupp4 (π : Nat → Nat) : Supp4 → Supp4
  | .s0 => .s0
  | .s1 a => .s1 (π a)
  | .s2 a b => Supp4.insert (π b) (.s1 (π a))
  | .s3 a b c => Supp4.insert (π c) (Supp4.insert (π b) (.s1 (π a)))
  | .s4 a b c d => Supp4.insert (π d) (Supp4.insert (π c) (Supp4.insert (π b) (.s1 (π a))))

theorem projRow1_valid {N1 N2 : Nat} {π : Nat → Nat} (hπ : ∀ x, x < N1 → π x < N2)
    {I : Row1} (hI : I.valid N1) : (projRow1 π I).valid N2 := by
  cases I with | empty => trivial | one i => exact hπ i hI

theorem projRow2_valid {N1 N2 : Nat} {π : Nat → Nat} (hπ : ∀ x, x < N1 → π x < N2)
    {I : Row2} (hI : I.valid N1) : (projRow2 π I).valid N2 := by
  cases I with
  | empty => trivial
  | one i => exact hπ i hI
  | two i j =>
    have hi := hπ i (Nat.lt_trans hI.1 hI.2)
    have hj := hπ j hI.2
    unfold projRow2; dsimp only
    by_cases he : π i = π j
    · simp only [he, ↓reduceIte]; exact hj
    · simp only [he, ↓reduceIte]
      by_cases hlt : π i < π j
      · simp only [hlt, ↓reduceIte]; exact ⟨hlt, hj⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨by omega, hi⟩

theorem projSupp4_sorted (π : Nat → Nat) (S : Supp4) : (projSupp4 π S).sorted := by
  cases S with
  | s0 => trivial
  | s1 _ => trivial
  | s2 a _ => exact Supp4.insert_sorted (show (Supp4.s1 (π a)).sorted from trivial)
  | s3 a _ _ => exact Supp4.insert_sorted (Supp4.insert_sorted (show (Supp4.s1 (π a)).sorted from trivial))
  | s4 a _ _ _ => exact Supp4.insert_sorted (Supp4.insert_sorted (Supp4.insert_sorted (show (Supp4.s1 (π a)).sorted from trivial)))

theorem mem_projRow2 (π : Nat → Nat) (z : Nat) (I : Row2) :
    (projRow2 π I).mem z ↔ ∃ x, I.mem x ∧ π x = z := by
  cases I with
  | empty => simp [projRow2, Row2.mem]
  | one i =>
    simp only [projRow2, Row2.mem]
    exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨x, hx, hπ⟩ => hx ▸ hπ.symm⟩
  | two i j =>
    unfold projRow2; dsimp only
    by_cases he : π i = π j
    · simp only [he, ↓reduceIte, Row2.mem]
      exact ⟨fun h => ⟨j, Or.inr rfl, h.symm⟩,
             fun ⟨x, hx, hπ⟩ => by rcases hx with rfl | rfl; exact (he.symm.trans hπ).symm; exact hπ.symm⟩
    · by_cases hlt : π i < π j
      · simp only [he, hlt, ↓reduceIte, Row2.mem]
        exact ⟨fun h => h.elim (fun e => ⟨i, Or.inl rfl, e.symm⟩) (fun e => ⟨j, Or.inr rfl, e.symm⟩),
               fun ⟨x, hx, hπ⟩ => hx.elim (fun e => Or.inl (e ▸ hπ.symm)) (fun e => Or.inr (e ▸ hπ.symm))⟩
      · simp only [he, hlt, ↓reduceIte, Row2.mem]
        exact ⟨fun h => h.elim (fun e => ⟨j, Or.inr rfl, e.symm⟩) (fun e => ⟨i, Or.inl rfl, e.symm⟩),
               fun ⟨x, hx, hπ⟩ => hx.elim (fun e => Or.inr (e ▸ hπ.symm)) (fun e => Or.inl (e ▸ hπ.symm))⟩

theorem mem_projSupp4 (π : Nat → Nat) (z : Nat) (S : Supp4) :
    (projSupp4 π S).mem z ↔ ∃ x, S.mem x ∧ π x = z := by
  cases S with
  | s0 => simp [projSupp4, Supp4.mem]
  | s1 a =>
    simp only [projSupp4, Supp4.mem]
    exact ⟨fun h => ⟨a, rfl, h.symm⟩, fun ⟨x, hx, hπ⟩ => hx ▸ hπ.symm⟩
  | s2 a b =>
    unfold projSupp4
    rw [Supp4.mem_insert (show (Supp4.s1 (π a)).size ≤ 3 by simp [Supp4.size])]
    simp only [Supp4.mem]
    constructor
    · rintro (rfl | rfl); exact ⟨b, Or.inr rfl, rfl⟩; exact ⟨a, Or.inl rfl, rfl⟩
    · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inr rfl; exact Or.inl rfl
  | s3 a b c =>
    unfold projSupp4
    have hsz : (Supp4.insert (π b) (.s1 (π a))).size ≤ 3 :=
      Nat.le_trans Supp4.insert_size_le (by simp [Supp4.size])
    rw [Supp4.mem_insert hsz, Supp4.mem_insert (show (Supp4.s1 (π a)).size ≤ 3 by simp [Supp4.size])]
    simp only [Supp4.mem]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨a, Or.inl rfl, rfl⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  | s4 a b c d =>
    unfold projSupp4
    have hsz1 : (Supp4.insert (π b) (.s1 (π a))).size ≤ 2 :=
      Nat.le_trans Supp4.insert_size_le (by simp [Supp4.size])
    have hsz2 : (Supp4.insert (π c) (Supp4.insert (π b) (.s1 (π a)))).size ≤ 3 :=
      Nat.le_trans Supp4.insert_size_le (Nat.add_le_add_right hsz1 1)
    rw [Supp4.mem_insert hsz2, Supp4.mem_insert (Nat.le_trans hsz1 (by decide)),
        Supp4.mem_insert (show (Supp4.s1 (π a)).size ≤ 3 by simp [Supp4.size])]
    simp only [Supp4.mem]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨a, Or.inl rfl, rfl⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

theorem projSupp4_unionRow2 {N1 N2 : Nat} {π : Nat → Nat} (hπ : ∀ x, x < N1 → π x < N2)
    {I J : Row2} (hI : I.valid N1) (_hJ : J.valid N1) :
    projSupp4 π (unionRow2 I J) = unionRow2 (projRow2 π I) (projRow2 π J) :=
  Supp4.eq_of_mem_iff
    (projSupp4_sorted π (unionRow2 I J))
    (unionRow2_sorted (projRow2_valid hπ hI) (projRow2 π J))
    (fun z => by
      rw [mem_projSupp4, mem_unionRow2, mem_projRow2, mem_projRow2]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (mem_unionRow2 x I J).mp hx with h1 | h2
        · exact Or.inl ⟨x, h1, rfl⟩
        · exact Or.inr ⟨x, h2, rfl⟩
      · rintro (⟨x, h1, rfl⟩ | ⟨x, h2, rfl⟩)
        · exact ⟨x, (mem_unionRow2 x I J).mpr (Or.inl h1), rfl⟩
        · exact ⟨x, (mem_unionRow2 x I J).mpr (Or.inr h2), rfl⟩)

theorem projRow2_unionRow1ToRow2 {N1 N2 : Nat} {π : Nat → Nat} (_hπ : ∀ x, x < N1 → π x < N2)
    {I J : Row1} (hI : I.valid N1) (hJ : J.valid N1) :
    projRow2 π (unionRow1ToRow2 I J) = unionRow1ToRow2 (projRow1 π I) (projRow1 π J) := by
  cases I with
  | empty => cases J <;> rfl
  | one i =>
    cases J with
    | empty => rfl
    | one j =>
      unfold unionRow1ToRow2 projRow1 projRow2; dsimp only
      by_cases he : i = j
      · subst he; simp
      · by_cases hlt : i < j
        · simp [he, hlt]
        · simp only [he, hlt, ↓reduceIte]
          by_cases hp : π i = π j
          · rw [hp]
          · by_cases hplt : π i < π j
            · have h1 : π j ≠ π i := Ne.symm hp
              have h2 : ¬ π j < π i := by omega
              simp only [h1, h2, hp, hplt, ↓reduceIte]
            · have h1 : π j ≠ π i := Ne.symm hp
              have h2 : π j < π i := by omega
              simp only [h1, h2, hp, hplt, ↓reduceIte]

/-! ## Section 2. Universal Odd Finite Abelian Groups & Coprime-6 Subclass -/

/-- Any finite abelian group of odd order encoded on `[0, N)` with explicit `add`, `neg`, `half`. -/
structure OddAbelian where
  N : Nat
  N_pos : 0 < N
  add : Nat → Nat → Nat
  neg : Nat → Nat
  half : Nat → Nat
  add_lt : ∀ a b, a < N → b < N → add a b < N
  neg_lt : ∀ a, a < N → neg a < N
  half_lt : ∀ a, a < N → half a < N
  add_comm : ∀ a b, a < N → b < N → add a b = add b a
  add_assoc : ∀ a b c, a < N → b < N → c < N → add (add a b) c = add a (add b c)
  zero_add : ∀ a, a < N → add 0 a = a
  add_neg : ∀ a, a < N → add a (neg a) = 0
  add_half : ∀ a, a < N → add (half a) (half a) = a
  two_inj : ∀ a, a < N → add a a = 0 → a = 0

/-- Finite abelian group with `gcd(|G|, 6) = 1`: `OddAbelian` plus injectivity of `×3`. -/
structure Coprime6Abelian extends OddAbelian where
  inv3 : Nat → Nat
  inv3_lt : ∀ a, a < N → inv3 a < N
  add_inv3 : ∀ a, a < N → add (add (inv3 a) (inv3 a)) (inv3 a) = a
  three_inj : ∀ a, a < N → add (add a a) a = 0 → a = 0

namespace OddAbelian

variable (G : OddAbelian)

def sub (a b : Nat) : Nat := G.add a (G.neg b)
def dbl (a : Nat) : Nat := G.add a a
def mul3 (a : Nat) : Nat := G.add (G.dbl a) a
def mul4 (a : Nat) : Nat := G.dbl (G.dbl a)
def mul5 (a : Nat) : Nat := G.add (G.mul4 a) a

theorem sub_lt {a b : Nat} (ha : a < G.N) (hb : b < G.N) : G.sub a b < G.N :=
  G.add_lt a (G.neg b) ha (G.neg_lt b hb)

theorem dbl_lt {a : Nat} (ha : a < G.N) : G.dbl a < G.N := G.add_lt a a ha ha
theorem mul3_lt {a : Nat} (ha : a < G.N) : G.mul3 a < G.N := G.add_lt _ a (G.dbl_lt ha) ha
theorem mul4_lt {a : Nat} (ha : a < G.N) : G.mul4 a < G.N := G.dbl_lt (G.dbl_lt ha)
theorem mul5_lt {a : Nat} (ha : a < G.N) : G.mul5 a < G.N := G.add_lt _ a (G.mul4_lt ha) ha

theorem add_zero {a : Nat} (ha : a < G.N) : G.add a 0 = a := by
  rw [G.add_comm a 0 ha G.N_pos, G.zero_add a ha]

theorem neg_add_self {a : Nat} (ha : a < G.N) : G.add (G.neg a) a = 0 := by
  rw [G.add_comm _ a (G.neg_lt a ha) ha, G.add_neg a ha]

theorem add_cancel_left {a b c : Nat} (ha : a < G.N) (hb : b < G.N) (hc : c < G.N)
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc _ a b (G.neg_lt a ha) ha hb, G.neg_add_self ha, G.zero_add b hb,
      ← G.add_assoc _ a c (G.neg_lt a ha) ha hc, G.neg_add_self ha, G.zero_add c hc] at h1
  exact h1

theorem add_cancel_right {a b c : Nat} (ha : a < G.N) (hb : b < G.N) (hc : c < G.N)
    (h : G.add a c = G.add b c) : a = b := by
  rw [G.add_comm a c ha hc, G.add_comm b c hb hc] at h
  exact G.add_cancel_left hc ha hb h

theorem sub_eq_zero_iff {a b : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.sub a b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : G.add a (G.neg b) = G.add b (G.neg b) := h.trans (G.add_neg b hb).symm
    exact G.add_cancel_right ha hb (G.neg_lt b hb) h1
  · intro h; subst h; exact G.add_neg a ha

theorem dbl_inj {a b : Nat} (ha : a < G.N) (hb : b < G.N) (h : G.dbl a = G.dbl b) : a = b := by
  have hsub : G.dbl (G.sub a b) = 0 := by
    unfold dbl at h ⊢; unfold sub
    have h1 : G.add (G.add a (G.neg b)) (G.add a (G.neg b)) =
        G.add (G.add a a) (G.add (G.neg b) (G.neg b)) := by
      rw [G.add_assoc a (G.neg b) _ ha (G.neg_lt b hb) (G.add_lt a _ ha (G.neg_lt b hb)),
          ← G.add_assoc (G.neg b) a (G.neg b) (G.neg_lt b hb) ha (G.neg_lt b hb),
          G.add_comm (G.neg b) a (G.neg_lt b hb) ha,
          G.add_assoc a (G.neg b) (G.neg b) ha (G.neg_lt b hb) (G.neg_lt b hb),
          ← G.add_assoc a a _ ha ha (G.add_lt _ _ (G.neg_lt b hb) (G.neg_lt b hb))]
    rw [h1, h]
    rw [G.add_assoc b b _ hb hb (G.add_lt _ _ (G.neg_lt b hb) (G.neg_lt b hb)),
        ← G.add_assoc b (G.neg b) (G.neg b) hb (G.neg_lt b hb) (G.neg_lt b hb),
        G.add_neg b hb, G.zero_add _ (G.neg_lt b hb), G.add_neg b hb]
  exact (G.sub_eq_zero_iff ha hb).mp (G.two_inj _ (G.sub_lt ha hb) hsub)

/-- Exact 3-AP predicate on a triple `(a, b, c)` in `G`. -/
def isAP3 (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  (G.add a c = G.dbl b ∨ G.add a b = G.dbl c ∨ G.add b c = G.dbl a)

instance (a b c : Nat) : Decidable (G.isAP3 a b c) := by
  unfold isAP3; infer_instance

theorem isAP3_symm_ab {a b c : Nat} (ha : a < G.N) (hb : b < G.N) :
    G.isAP3 a b c ↔ G.isAP3 b a c := by
  unfold isAP3
  rw [G.add_comm a b ha hb]
  constructor
  · rintro ⟨h1, h2, h3, h4 | h5 | h6⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inr h4)⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inl h5)⟩
    · exact ⟨h1.symm, h3, h2, Or.inl h6⟩
  · rintro ⟨h1, h2, h3, h4 | h5 | h6⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inr h4)⟩
    · exact ⟨h1.symm, h3, h2, Or.inr (Or.inl h5)⟩
    · exact ⟨h1.symm, h3, h2, Or.inl h6⟩

theorem isAP3_symm_bc {a b c : Nat} (hb : b < G.N) (hc : c < G.N) :
    G.isAP3 a b c ↔ G.isAP3 a c b := by
  unfold isAP3
  rw [G.add_comm b c hb hc]
  constructor
  · rintro ⟨h1, h2, h3, h4 | h5 | h6⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inl h4)⟩
    · exact ⟨h2, h1, h3.symm, Or.inl h5⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inr h6)⟩
  · rintro ⟨h1, h2, h3, h4 | h5 | h6⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inl h4)⟩
    · exact ⟨h2, h1, h3.symm, Or.inl h5⟩
    · exact ⟨h2, h1, h3.symm, Or.inr (Or.inr h6)⟩

/-- Exact 3-AP containment test on a `Supp4`. -/
def hasAP3Supp4 : Supp4 → Prop
  | .s0 => False
  | .s1 _ => False
  | .s2 _ _ => False
  | .s3 a b c => G.isAP3 a b c
  | .s4 a b c d => G.isAP3 a b c ∨ G.isAP3 a b d ∨ G.isAP3 a c d ∨ G.isAP3 b c d

instance (S : Supp4) : Decidable (G.hasAP3Supp4 S) := by
  cases S <;> unfold hasAP3Supp4 <;> infer_instance

end OddAbelian

/-! ### Concrete Group Constructors: `F_3^n`, `ℤ/Mℤ`, Direct Products `G1 × G2`, Powers `G^n` -/

/-- `F_3^n` as an `OddAbelian` group (`half x = -x` because `2 = -1` in `F_3`!). -/
def f3Group (n : Nat) : OddAbelian where
  N := 3 ^ n
  N_pos := pow3_pos n
  add := f3Add n
  neg := f3Neg n
  half := f3Neg n
  add_lt := fun a b _ _ => f3Add_lt n a b
  neg_lt := fun a _ => f3Neg_lt n a
  half_lt := fun a _ => f3Neg_lt n a
  add_comm := fun a b _ _ => f3Add_comm n a b
  add_assoc := fun a b c _ _ _ => f3Add_assoc n a b c
  zero_add := fun a ha => f3Zero_add n a ha
  add_neg := fun a _ => f3Add_neg_self n a
  add_half := fun a ha => by rw [f3Add_self_eq_neg, f3Neg_neg n a ha]
  two_inj := fun a ha h => by
    rw [f3Add_self_eq_neg] at h
    have h1 := congrArg (f3Neg n) h
    rw [f3Neg_neg n a ha, f3Neg_zero] at h1
    exact h1

theorem f3Group_isAP3_iff {n a b c : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n) :
    (f3Group n).isAP3 a b c ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f3Third n a b = c := by
  unfold OddAbelian.isAP3 OddAbelian.dbl f3Group; dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4 | h5 | h6⟩
    · refine ⟨h1, h2, h3, ?_⟩
      rw [f3Add_self_eq_neg] at h4
      have h5 : f3Add n (f3Add n a b) c = 0 := by
        have : f3Add n (f3Add n a b) c = f3Add n (f3Add n a c) b := by
          rw [f3Add_assoc, f3Add_comm n b c, ← f3Add_assoc]
        rw [this, h4, f3Add_comm, f3Add_neg_self]
      exact (f3Third_eq_iff ha hb hc).mpr h5
    · refine ⟨h1, h2, h3, ?_⟩
      rw [f3Add_self_eq_neg] at h5
      have h6 : f3Add n (f3Add n a b) c = 0 := by rw [h5, f3Add_comm, f3Add_neg_self]
      exact (f3Third_eq_iff ha hb hc).mpr h6
    · refine ⟨h1, h2, h3, ?_⟩
      rw [f3Add_self_eq_neg] at h6
      have h7 : f3Add n (f3Add n a b) c = 0 := by
        rw [f3Add_assoc, h6, f3Add_neg_self]
      exact (f3Third_eq_iff ha hb hc).mpr h7
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, Or.inr (Or.inl ?_)⟩
    rw [f3Add_self_eq_neg]
    have h5 := (f3Third_eq_iff ha hb hc).mp h4
    have h6 := congrArg (fun x => f3Add n x (f3Neg n c)) h5
    rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n _ (f3Add_lt n a b), f3Zero_add n _ (f3Neg_lt n c)] at h6
    exact h6

/-- Cyclic group `ℤ/Mℤ` for any odd `M ≥ 1`. -/
def zModOdd (M : Nat) (hM : 0 < M) (hodd : M % 2 = 1) : OddAbelian where
  N := M
  N_pos := hM
  add := fun a b => (a + b) % M
  neg := fun a => (M - a % M) % M
  half := fun a => if a % 2 = 0 then (a / 2) % M else ((a + M) / 2) % M
  add_lt := fun _ _ _ _ => Nat.mod_lt _ hM
  neg_lt := fun _ _ => Nat.mod_lt _ hM
  half_lt := fun _ _ => by split <;> exact Nat.mod_lt _ hM
  add_comm := fun a b _ _ => by rw [Nat.add_comm]
  add_assoc := fun a b c _ _ _ => by simp [Nat.add_assoc]
  zero_add := fun a ha => by rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
  add_neg := fun a ha => by
    rw [Nat.mod_eq_of_lt ha]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [Nat.mod_eq_of_lt (by omega : M - a < M), show a + (M - a) = M by omega, Nat.mod_self]
  add_half := fun a ha => by
    by_cases hev : a % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hlt : a / 2 < M := by omega
      rw [Nat.mod_eq_of_lt hlt, show a / 2 + a / 2 = a by omega, Nat.mod_eq_of_lt ha]
    · simp only [hev, ↓reduceIte]
      have hlt : (a + M) / 2 < M := by omega
      rw [Nat.mod_eq_of_lt hlt, show (a + M) / 2 + (a + M) / 2 = a + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  two_inj := fun a ha h => by
    have hlt : a + a < 2 * M := by omega
    by_cases h1 : a + a < M
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : (a + a) % M = a + a - M := by
        have hstep : (a + a) % M = ((a + a - M) + M) % M := congrArg (· % M) (by omega)
        rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a + a - M < M)]
      rw [this] at h; omega

/-- Cyclic group `ℤ/Mℤ` with `gcd(M, 6) = 1` (`M % 2 = 1` and `M % 3 ≠ 0`). -/
def zModCoprime6 (M : Nat) (hM : 0 < M) (h2 : M % 2 = 1) (h3 : M % 3 ≠ 0) : Coprime6Abelian where
  toOddAbelian := zModOdd M hM h2
  inv3 := fun a =>
    if a % 3 = 0 then (a / 3) % M
    else if (a + M) % 3 = 0 then ((a + M) / 3) % M
    else ((a + 2 * M) / 3) % M
  inv3_lt := fun _ _ => by split <;> (try split) <;> exact Nat.mod_lt _ hM
  add_inv3 := fun a ha => by
    have haM : a < M := ha
    change (((if a % 3 = 0 then (a / 3) % M else if (a + M) % 3 = 0 then ((a + M) / 3) % M else ((a + 2 * M) / 3) % M) +
             (if a % 3 = 0 then (a / 3) % M else if (a + M) % 3 = 0 then ((a + M) / 3) % M else ((a + 2 * M) / 3) % M)) % M +
            (if a % 3 = 0 then (a / 3) % M else if (a + M) % 3 = 0 then ((a + M) / 3) % M else ((a + 2 * M) / 3) % M)) % M = a
    have htriple : ∀ k, k < M → ((k + k) % M + k) % M = (3 * k) % M := fun k _ => by
      rw [Nat.mod_add_mod]; congr 1; omega
    by_cases c0 : a % 3 = 0
    · simp only [c0, ↓reduceIte]
      have hk : a / 3 < M := by omega
      rw [Nat.mod_eq_of_lt hk, htriple _ hk, show 3 * (a / 3) = a by omega, Nat.mod_eq_of_lt haM]
    · by_cases c1 : (a + M) % 3 = 0
      · simp only [c0, c1, ↓reduceIte]
        have hk : (a + M) / 3 < M := by omega
        rw [Nat.mod_eq_of_lt hk, htriple _ hk, show 3 * ((a + M) / 3) = a + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt haM]
      · simp only [c0, c1, ↓reduceIte]
        have c2 : (a + 2 * M) % 3 = 0 := by
          have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
          have hM3 : M % 3 = 1 ∨ M % 3 = 2 := by omega
          rcases ha3 with ha3 | ha3 <;> rcases hM3 with hM3 | hM3 <;> omega
        have hk : (a + 2 * M) / 3 < M := by omega
        rw [Nat.mod_eq_of_lt hk, htriple _ hk, show 3 * ((a + 2 * M) / 3) = a + 2 * M by omega,
            show a + 2 * M = a + M * 2 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haM]
  three_inj := fun a ha h => by
    have haM : a < M := ha
    change ((a + a) % M + a) % M = 0 at h
    rw [Nat.mod_add_mod] at h
    have h3a : (3 * a) % M = 0 := by rw [show 3 * a = a + a + a by omega]; exact h
    by_cases c1 : 3 * a < M
    · rw [Nat.mod_eq_of_lt c1] at h3a; omega
    · by_cases c2 : 3 * a < 2 * M
      · have : (3 * a) % M = 3 * a - M := by
          have hstep : (3 * a) % M = ((3 * a - M) + M) % M := congrArg (· % M) (by omega)
          rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 3 * a - M < M)]
        rw [this] at h3a; omega
      · have : (3 * a) % M = 3 * a - 2 * M := by
          have hstep : (3 * a) % M = ((3 * a - 2 * M) + M * 2) % M := congrArg (· % M) (by omega)
          rw [hstep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 3 * a - 2 * M < M)]
        rw [this] at h3a; omega

/-- Direct product `G1 × G2` of any two `OddAbelian` groups, encoded by `x ↦ (x % G1.N, x / G1.N)`. -/
def prodOdd (G1 G2 : OddAbelian) : OddAbelian where
  N := G1.N * G2.N
  N_pos := Nat.mul_pos G1.N_pos G2.N_pos
  add := fun x y => G1.add (x % G1.N) (y % G1.N) + G1.N * G2.add (x / G1.N) (y / G1.N)
  neg := fun x => G1.neg (x % G1.N) + G1.N * G2.neg (x / G1.N)
  half := fun x => G1.half (x % G1.N) + G1.N * G2.half (x / G1.N)
  add_lt := fun x y hx hy => by
    have h1 := G1.add_lt _ _ (Nat.mod_lt x G1.N_pos) (Nat.mod_lt y G1.N_pos)
    have h2 := G2.add_lt _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)
    have : G1.N * G2.add (x / G1.N) (y / G1.N) + G1.N ≤ G1.N * G2.N := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left G1.N h2
    omega
  neg_lt := fun x hx => by
    have h1 := G1.neg_lt _ (Nat.mod_lt x G1.N_pos)
    have h2 := G2.neg_lt _ (Nat.div_lt_of_lt_mul hx)
    have : G1.N * G2.neg (x / G1.N) + G1.N ≤ G1.N * G2.N := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left G1.N h2
    omega
  half_lt := fun x hx => by
    have h1 := G1.half_lt _ (Nat.mod_lt x G1.N_pos)
    have h2 := G2.half_lt _ (Nat.div_lt_of_lt_mul hx)
    have : G1.N * G2.half (x / G1.N) + G1.N ≤ G1.N * G2.N := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left G1.N h2
    omega
  add_comm := fun x y hx hy => by
    rw [G1.add_comm _ _ (Nat.mod_lt x G1.N_pos) (Nat.mod_lt y G1.N_pos),
        G2.add_comm _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)]
  add_assoc := fun x y z hx hy hz => by
    have h1xy := G1.add_lt _ _ (Nat.mod_lt x G1.N_pos) (Nat.mod_lt y G1.N_pos)
    have h1yz := G1.add_lt _ _ (Nat.mod_lt y G1.N_pos) (Nat.mod_lt z G1.N_pos)
    have h2xy := G2.add_lt _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)
    have h2yz := G2.add_lt _ _ (Nat.div_lt_of_lt_mul hy) (Nat.div_lt_of_lt_mul hz)
    have hmod : ∀ a b, a < G1.N → (a + G1.N * b) % G1.N = a := fun a b ha => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : ∀ a b, a < G1.N → (a + G1.N * b) / G1.N = b := fun a b ha => by
      rw [Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hmod _ _ h1xy, hdiv _ _ h1xy, hmod _ _ h1yz, hdiv _ _ h1yz,
        G1.add_assoc _ _ _ (Nat.mod_lt x G1.N_pos) (Nat.mod_lt y G1.N_pos) (Nat.mod_lt z G1.N_pos),
        G2.add_assoc _ _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy) (Nat.div_lt_of_lt_mul hz)]
  zero_add := fun x hx => by
    rw [Nat.zero_mod, Nat.zero_div, G1.zero_add _ (Nat.mod_lt x G1.N_pos),
        G2.zero_add _ (Nat.div_lt_of_lt_mul hx), Nat.add_comm, Nat.div_add_mod]
  add_neg := fun x hx => by
    have h1 := G1.neg_lt _ (Nat.mod_lt x G1.N_pos)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
        Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt h1, Nat.zero_add,
        G1.add_neg _ (Nat.mod_lt x G1.N_pos), G2.add_neg _ (Nat.div_lt_of_lt_mul hx)]
    simp
  add_half := fun x hx => by
    have h1 := G1.half_lt _ (Nat.mod_lt x G1.N_pos)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
        Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt h1, Nat.zero_add,
        G1.add_half _ (Nat.mod_lt x G1.N_pos), G2.add_half _ (Nat.div_lt_of_lt_mul hx),
        Nat.add_comm, Nat.div_add_mod]
  two_inj := fun x hx h => by
    have h1 : G1.add (x % G1.N) (x % G1.N) = 0 := by omega
    have h2 : G1.N * G2.add (x / G1.N) (x / G1.N) = 0 := by omega
    have hx1 : x % G1.N = 0 := G1.two_inj _ (Nat.mod_lt x G1.N_pos) h1
    have h2' : G2.add (x / G1.N) (x / G1.N) = 0 := by
      rcases Nat.mul_eq_zero.mp h2 with hN | hg2
      · have := G1.N_pos; omega
      · exact hg2
    have hx2 : x / G1.N = 0 := G2.two_inj _ (Nat.div_lt_of_lt_mul hx) h2'
    have := Nat.div_add_mod x G1.N; rw [hx1, hx2] at this; omega

/-- Direct product `G1 × G2` of two `Coprime6Abelian` groups. -/
def prodCoprime6 (G1 G2 : Coprime6Abelian) : Coprime6Abelian where
  toOddAbelian := prodOdd G1.toOddAbelian G2.toOddAbelian
  inv3 := fun x => G1.inv3 (x % G1.N) + G1.N * G2.inv3 (x / G1.N)
  inv3_lt := fun x hx => by
    change G1.inv3 (x % G1.N) + G1.N * G2.inv3 (x / G1.N) < G1.N * G2.N
    have h1 := G1.inv3_lt _ (Nat.mod_lt x G1.N_pos)
    have h2 := G2.inv3_lt _ (Nat.div_lt_of_lt_mul hx)
    have : G1.N * G2.inv3 (x / G1.N) + G1.N ≤ G1.N * G2.N := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left G1.N h2
    omega
  add_inv3 := fun x hx => by
    dsimp only [prodOdd]
    have hi1 := G1.inv3_lt _ (Nat.mod_lt x G1.N_pos)
    have hi2 := G2.inv3_lt _ (Nat.div_lt_of_lt_mul hx)
    have hmod : ∀ a b, a < G1.N → (a + G1.N * b) % G1.N = a := fun a b ha => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : ∀ a b, a < G1.N → (a + G1.N * b) / G1.N = b := fun a b ha => by
      rw [Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt ha, Nat.zero_add]
    have hd1 := G1.add_lt _ _ hi1 hi1
    rw [hmod _ _ hi1, hdiv _ _ hi1, hmod _ _ hd1, hdiv _ _ hd1,
        G1.add_inv3 _ (Nat.mod_lt x G1.N_pos), G2.add_inv3 _ (Nat.div_lt_of_lt_mul hx),
        Nat.add_comm, Nat.div_add_mod]
  three_inj := fun x hx h => by
    dsimp only [prodOdd] at h
    have hd1 := G1.add_lt _ _ (Nat.mod_lt x G1.N_pos) (Nat.mod_lt x G1.N_pos)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1,
        Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt hd1, Nat.zero_add] at h
    have h1 : G1.add (G1.add (x % G1.N) (x % G1.N)) (x % G1.N) = 0 := by omega
    have h2 : G1.N * G2.add (G2.add (x / G1.N) (x / G1.N)) (x / G1.N) = 0 := by omega
    have hx1 : x % G1.N = 0 := G1.three_inj _ (Nat.mod_lt x G1.N_pos) h1
    have h2' : G2.add (G2.add (x / G1.N) (x / G1.N)) (x / G1.N) = 0 := by
      rcases Nat.mul_eq_zero.mp h2 with hN | hg2
      · have := G1.N_pos; omega
      · exact hg2
    have hx2 : x / G1.N = 0 := G2.three_inj _ (Nat.div_lt_of_lt_mul hx) h2'
    have := Nat.div_add_mod x G1.N; rw [hx1, hx2] at this; omega

/-- `n`-fold Cartesian power `G^n` of any `Coprime6Abelian` group (covers `F_p^n` for all primes `p ≥ 5`). -/
def powCoprime6 (G : Coprime6Abelian) : Nat → Coprime6Abelian
  | 0 => zModCoprime6 1 (by decide) (by decide) (by decide)
  | n + 1 => prodCoprime6 G (powCoprime6 G n)

theorem powCoprime6_N (G : Coprime6Abelian) (n : Nat) : (powCoprime6 G n).N = G.N ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change G.N * (powCoprime6 G k).N = G.N ^ (k + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

/-- `F_p^n` for any `p` with `p % 2 = 1` and `p % 3 ≠ 0` (in particular every prime `p ≥ 5`). -/
def fpVecGroup (p : Nat) (hp : 0 < p) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) (n : Nat) : Coprime6Abelian :=
  powCoprime6 (zModCoprime6 p hp h2 h3) n

theorem fpVecGroup_N (p : Nat) (hp : 0 < p) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) (n : Nat) :
    (fpVecGroup p hp h2 h3 n).N = p ^ n :=
  powCoprime6_N (zModCoprime6 p hp h2 h3) n

/-! ## Section 3. Literal Full-Localizing `FeasibleL2LocPlus` & Constructive SoS Engine `FeasibleL2LocSoS` -/

/-- Literal Full-Localizing Order-2 Nonnegative Lasserre Feasibility on `H_3(G)`. -/
structure FeasibleL2LocPlus (G : OddAbelian) (D : Int) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = D
  nonneg : ∀ S : Supp4, 0 ≤ μ S
  ap3_zero : ∀ S : Supp4, S.valid G.N → G.hasAP3Supp4 S → μ S = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 G.N μ v
  loc1_psd : ∀ a b c : Nat, a < G.N → b < G.N → c < G.N → G.isAP3 a b c →
    ∀ v : Row1 → Int, 0 ≤ quadLoc1 G.N μ a b c v

/-- 3-AP-free subset predicate on `G`. -/
def IsAP3FreeG (G : OddAbelian) (A : Nat → Bool) : Prop :=
  ∀ a b c, a < G.N → b < G.N → c < G.N → G.isAP3 a b c → ¬ (A a = true ∧ A b = true ∧ A c = true)

/-- **LITERAL SOUNDNESS**: Every 3-AP-free subset `A ⊆ G` yields a valid `FeasibleL2LocPlus G 1 (indSupp4 A)`! -/
theorem indicator_feasibleL2LocPlus (G : OddAbelian) (A : Nat → Bool) (hFree : IsAP3FreeG G A) :
    FeasibleL2LocPlus G 1 (indSupp4 A) ∧
    sumObj G.N (indSupp4 A) = sumRange G.N (fun x => bInt (A x = true)) := by
  have bsq : ∀ p : Prop, [Decidable p] → bInt p * bInt p = bInt p := fun p _ => by
    by_cases hp : p; rw [bInt_pos hp]; decide; rw [bInt_neg hp]; decide
  have hins : ∀ x S, S.size ≤ 3 → indSupp4 A (Supp4.insert x S) = indSupp4 A S * bInt (A x = true) := by
    intro x S hsz
    cases S with
    | s0 => simp [Supp4.insert, indSupp4]
    | s1 a =>
      unfold Supp4.insert; by_cases h1 : x < a
      · simp only [h1, ↓reduceIte, indSupp4]; ac_rfl
      · by_cases h2 : x = a
        · subst h2; simp only [h1, ↓reduceIte, indSupp4, bsq]
        · simp only [h1, h2, ↓reduceIte, indSupp4]
    | s2 a b =>
      unfold Supp4.insert; by_cases h1 : x < a
      · simp only [h1, ↓reduceIte, indSupp4]; ac_rfl
      · by_cases h2 : x = a
        · subst h2; simp only [h1, ↓reduceIte, indSupp4]
          calc bInt (A x = true) * bInt (A b = true)
              = (bInt (A x = true) * bInt (A x = true)) * bInt (A b = true) := by rw [bsq]
            _ = bInt (A x = true) * bInt (A b = true) * bInt (A x = true) := by ac_rfl
        · by_cases h3 : x < b
          · simp only [h1, h2, h3, ↓reduceIte, indSupp4]; ac_rfl
          · by_cases h4 : x = b
            · subst h4; simp only [h1, h2, h3, ↓reduceIte, indSupp4]; rw [Int.mul_assoc, bsq]
            · simp only [h1, h2, h3, h4, ↓reduceIte, indSupp4]
    | s3 a b c =>
      unfold Supp4.insert; by_cases h1 : x < a
      · simp only [h1, ↓reduceIte, indSupp4]; ac_rfl
      · by_cases h2 : x = a
        · subst h2; simp only [h1, ↓reduceIte, indSupp4]
          calc bInt (A x = true) * bInt (A b = true) * bInt (A c = true)
              = (bInt (A x = true) * bInt (A x = true)) * bInt (A b = true) * bInt (A c = true) := by rw [bsq]
            _ = bInt (A x = true) * bInt (A b = true) * bInt (A c = true) * bInt (A x = true) := by ac_rfl
        · by_cases h3 : x < b
          · simp only [h1, h2, h3, ↓reduceIte, indSupp4]; ac_rfl
          · by_cases h4 : x = b
            · subst h4; simp only [h1, h2, h3, ↓reduceIte, indSupp4]
              calc bInt (A a = true) * bInt (A x = true) * bInt (A c = true)
                  = bInt (A a = true) * (bInt (A x = true) * bInt (A x = true)) * bInt (A c = true) := by rw [bsq]
                _ = bInt (A a = true) * bInt (A x = true) * bInt (A c = true) * bInt (A x = true) := by ac_rfl
            · by_cases h5 : x < c
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, indSupp4]; ac_rfl
              · by_cases h6 : x = c
                · subst h6; simp only [h1, h2, h3, h4, h5, ↓reduceIte, indSupp4]
                  rw [Int.mul_assoc (bInt (A a = true) * bInt (A b = true)), bsq]
                · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, indSupp4]
    | s4 _ _ _ _ => simp [Supp4.size] at hsz
  let r2 : Row2 → Int := fun R =>
    match R with | .empty => 1 | .one i => bInt (A i = true) | .two i j => bInt (A i = true) * bInt (A j = true)
  have hr2_of : ∀ I : Row2, indSupp4 A (Supp4.ofRow2 I) = r2 I := fun I => by cases I <;> rfl
  have hind_mul : ∀ I J : Row2, indSupp4 A (unionRow2 I J) = r2 I * r2 J := by
    intro I J; cases J with
    | empty => simp [unionRow2, hr2_of, r2]
    | one j =>
      unfold unionRow2; rw [hins j _ (Nat.le_trans (ofRow2_size_le_2 I) (by decide)), hr2_of]
    | two j1 j2 =>
      unfold unionRow2
      have hsz1 : (Supp4.insert j1 (Supp4.ofRow2 I)).size ≤ 3 :=
        Nat.le_trans Supp4.insert_size_le (Nat.add_le_add_right (ofRow2_size_le_2 I) 1)
      rw [hins j2 _ hsz1, hins j1 _ (Nat.le_trans (ofRow2_size_le_2 I) (by decide)), hr2_of, Int.mul_assoc]
  have hzero3 : ∀ a b c, a < G.N → b < G.N → c < G.N → G.isAP3 a b c →
      bInt (A a = true) * bInt (A b = true) * bInt (A c = true) = 0 := by
    intro a b c ha hb hc hap
    have hna := hFree a b c ha hb hc hap
    by_cases ha' : A a = true
    · by_cases hb' : A b = true
      · have hc' : ¬ A c = true := fun hc' => hna ⟨ha', hb', hc'⟩
        rw [bInt_neg hc', Int.mul_zero]
      · rw [bInt_neg hb', Int.mul_zero, Int.zero_mul]
    · rw [bInt_neg ha', Int.zero_mul, Int.zero_mul]
  refine ⟨⟨by decide, rfl, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro S; cases S <;> simp only [indSupp4]
    · decide
    · exact bInt_nonneg _
    · exact Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)
    · exact Int.mul_nonneg (Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)) (bInt_nonneg _)
    · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)) (bInt_nonneg _)) (bInt_nonneg _)
  · intro S hSv hAp
    cases S with
    | s0 | s1 _ | s2 _ _ => cases hAp
    | s3 a b c =>
      exact hzero3 a b c (Nat.lt_trans hSv.1 (Nat.lt_trans hSv.2.1 hSv.2.2)) (Nat.lt_trans hSv.2.1 hSv.2.2) hSv.2.2 hAp
    | s4 a b c d =>
      have ha : a < G.N := Nat.lt_trans hSv.1 (Nat.lt_trans hSv.2.1 (Nat.lt_trans hSv.2.2.1 hSv.2.2.2))
      have hb : b < G.N := Nat.lt_trans hSv.2.1 (Nat.lt_trans hSv.2.2.1 hSv.2.2.2)
      have hc : c < G.N := Nat.lt_trans hSv.2.2.1 hSv.2.2.2
      have hd : d < G.N := hSv.2.2.2
      simp only [indSupp4]
      rcases hAp with h1 | h2 | h3 | h4
      · rw [hzero3 a b c ha hb hc h1, Int.zero_mul]
      · have : bInt (A a = true) * bInt (A b = true) * bInt (A c = true) * bInt (A d = true) =
            (bInt (A a = true) * bInt (A b = true) * bInt (A d = true)) * bInt (A c = true) := by ac_rfl
        rw [this, hzero3 a b d ha hb hd h2, Int.zero_mul]
      · have : bInt (A a = true) * bInt (A b = true) * bInt (A c = true) * bInt (A d = true) =
            (bInt (A a = true) * bInt (A c = true) * bInt (A d = true)) * bInt (A b = true) := by ac_rfl
        rw [this, hzero3 a c d ha hc hd h3, Int.zero_mul]
      · have : bInt (A a = true) * bInt (A b = true) * bInt (A c = true) * bInt (A d = true) =
            (bInt (A b = true) * bInt (A c = true) * bInt (A d = true)) * bInt (A a = true) := by ac_rfl
        rw [this, hzero3 b c d hb hc hd h4, Int.zero_mul]
  · intro v
    have hq : quadL2 G.N (indSupp4 A) v =
        sumRows G.N (fun I => v I * r2 I) * sumRows G.N (fun I => v I * r2 I) := by
      unfold quadL2
      rw [← sumRows_mul_sumRows]
      apply sumRows_congr; intro I _
      apply sumRows_congr; intro J _
      rw [hind_mul I J]; ac_rfl
    rw [hq]; exact Lasserre2Cert.sq_nonneg _
  · intro a b c ha hb hc hap v
    exact indicator_loc1F3_nonneg G.N a b c A (hFree a b c ha hb hc hap) v

/-! ### Constructive Finite Sum-of-Squares Algebra (`HasSoS2`, `HasSoS1`, Kronecker Product) -/

/-- Exact finite Sum-of-Squares evaluation on `Row2`: `∑_{(w, L) ∈ terms} w * L(I) * L(J)`. -/
def evalSoS2 (terms : List (Int × (Row2 → Int))) (I J : Row2) : Int :=
  (terms.map (fun t => t.1 * t.2 I * t.2 J)).sum

/-- Exact finite Sum-of-Squares evaluation on `Row1`: `∑_{(w, L) ∈ terms} w * L(I) * L(J)`. -/
def evalSoS1 (terms : List (Int × (Row1 → Int))) (I J : Row1) : Int :=
  (terms.map (fun t => t.1 * t.2 I * t.2 J)).sum

/-- Constructive scaled finite SoS decomposition for a matrix `M` on `Row2`. -/
def HasSoS2 (N : Nat) (M : Row2 → Row2 → Int) : Prop :=
  ∃ (S : Int) (terms : List (Int × (Row2 → Int))),
    0 < S ∧
    (∀ t ∈ terms, 0 ≤ t.1) ∧
    (∀ I J, I.valid N → J.valid N → S * M I J = evalSoS2 terms I J)

/-- Constructive scaled finite SoS decomposition for a matrix `M` on `Row1`. -/
def HasSoS1 (N : Nat) (M : Row1 → Row1 → Int) : Prop :=
  ∃ (S : Int) (terms : List (Int × (Row1 → Int))),
    0 < S ∧
    (∀ t ∈ terms, 0 ≤ t.1) ∧
    (∀ I J, I.valid N → J.valid N → S * M I J = evalSoS1 terms I J)

/-- Helper: distributive list sums for SoS combinators. -/
private theorem list_sum_append (A B : List Int) : (A ++ B).sum = A.sum + B.sum := by
  induction A with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem list_sum_mul_left_int (c : Int) (L : List Int) :
    (L.map (fun x => c * x)).sum = c * L.sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_mul_right_int (L : List Int) (c : Int) :
    (L.map (fun x => x * c)).sum = L.sum * c := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem evalSoS2_quad (N : Nat) (terms : List (Int × (Row2 → Int))) (v : Row2 → Int) :
    sumRows N (fun I => sumRows N (fun J => v I * v J * evalSoS2 terms I J)) =
    (terms.map (fun t => t.1 * (sumRows N (fun I => v I * t.2 I) * sumRows N (fun I => v I * t.2 I)))).sum := by
  induction terms with
  | nil =>
    simp only [evalSoS2, List.map_nil, List.sum_nil]
    have h0 : ∀ I, I.valid N → sumRows N (fun J => v I * v J * 0) = 0 := fun I _ => by
      have h1 : ∀ J, J.valid N → v I * v J * 0 = 0 := fun J _ => Int.mul_zero _
      rw [sumRows_congr h1]; unfold sumRows sumPairs
      rw [sumRange_eq_zero (fun _ _ => rfl), sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
    rw [sumRows_congr h0]; unfold sumRows sumPairs
    rw [sumRange_eq_zero (fun _ _ => rfl), sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
  | cons t ts ih =>
    simp only [evalSoS2, List.map_cons, List.sum_cons] at ih ⊢
    have hsplit : sumRows N (fun I => sumRows N (fun J => v I * v J * (t.1 * t.2 I * t.2 J + (ts.map (fun t => t.1 * t.2 I * t.2 J)).sum))) =
        sumRows N (fun I => sumRows N (fun J => v I * v J * (t.1 * t.2 I * t.2 J))) +
        sumRows N (fun I => sumRows N (fun J => v I * v J * (ts.map (fun t => t.1 * t.2 I * t.2 J)).sum)) := by
      rw [← sumRows_add_fn]
      apply sumRows_congr; intro I _
      rw [← sumRows_add_fn]
      apply sumRows_congr; intro J _
      rw [Int.mul_add]
    rw [hsplit, ih]
    congr 1
    rw [← sumRows_mul_sumRows, ← sumRows_mul_left]
    apply sumRows_congr; intro I _
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro J _
    ac_rfl

theorem evalSoS1_quad (N : Nat) (terms : List (Int × (Row1 → Int))) (v : Row1 → Int) :
    sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * evalSoS1 terms I J)) =
    (terms.map (fun t => t.1 * (sumRows1 N (fun I => v I * t.2 I) * sumRows1 N (fun I => v I * t.2 I)))).sum := by
  induction terms with
  | nil =>
    simp only [evalSoS1, List.map_nil, List.sum_nil]
    have h0 : ∀ I, I.valid N → sumRows1 N (fun J => v I * v J * 0) = 0 := fun I _ => by
      have h1 : ∀ J, J.valid N → v I * v J * 0 = 0 := fun J _ => Int.mul_zero _
      rw [sumRows1_congr h1]; unfold sumRows1; rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
    rw [sumRows1_congr h0]; unfold sumRows1; rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
  | cons t ts ih =>
    simp only [evalSoS1, List.map_cons, List.sum_cons] at ih ⊢
    have hsplit : sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * (t.1 * t.2 I * t.2 J + (ts.map (fun t => t.1 * t.2 I * t.2 J)).sum))) =
        sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * (t.1 * t.2 I * t.2 J))) +
        sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * (ts.map (fun t => t.1 * t.2 I * t.2 J)).sum)) := by
      rw [← sumRows1_add]
      apply sumRows1_congr; intro I _
      rw [← sumRows1_add]
      apply sumRows1_congr; intro J _
      rw [Int.mul_add]
    rw [hsplit, ih]
    congr 1
    rw [sumRows1_mul_sumRows1, ← sumRows1_mul_left]
    apply sumRows1_congr; intro I _
    rw [← sumRows1_mul_left]
    apply sumRows1_congr; intro J _
    ac_rfl

theorem HasSoS2_nonneg_quad {N : Nat} {M : Row2 → Row2 → Int} (h : HasSoS2 N M) (v : Row2 → Int) :
    0 ≤ sumRows N (fun I => sumRows N (fun J => v I * v J * M I J)) := by
  rcases h with ⟨S, terms, hS, hw, hEq⟩
  have hmul : S * sumRows N (fun I => sumRows N (fun J => v I * v J * M I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * evalSoS2 terms I J)) := by
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro I hI
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro J hJ
    rw [← hEq I J hI hJ]; ac_rfl
  rw [evalSoS2_quad] at hmul
  have hnn : ∀ (L : List (Int × (Row2 → Int))), (∀ t ∈ L, 0 ≤ t.1) →
      0 ≤ (L.map (fun t => t.1 * (sumRows N (fun I => v I * t.2 I) * sumRows N (fun I => v I * t.2 I)))).sum := by
    intro L; induction L with
    | nil => intro _; exact Int.le_refl (0 : Int)
    | cons a as ih =>
      intro hL; simp only [List.map_cons, List.sum_cons]
      have h1 := Int.mul_nonneg (hL a (List.Mem.head as)) (Lasserre2Cert.sq_nonneg (sumRows N (fun I => v I * a.2 I)))
      have h2 := ih (fun t ht => hL t (List.Mem.tail a ht))
      omega
  have hprod : 0 ≤ S * sumRows N (fun I => sumRows N (fun J => v I * v J * M I J)) := hmul ▸ hnn terms hw
  by_cases hq : 0 ≤ sumRows N (fun I => sumRows N (fun J => v I * v J * M I J))
  · exact hq
  · exfalso
    have hneg : 0 < - sumRows N (fun I => sumRows N (fun J => v I * v J * M I J)) := by omega
    have hp := Int.mul_pos hS hneg
    rw [Int.mul_neg] at hp; omega

theorem HasSoS1_nonneg_quad {N : Nat} {M : Row1 → Row1 → Int} (h : HasSoS1 N M) (v : Row1 → Int) :
    0 ≤ sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M I J)) := by
  rcases h with ⟨S, terms, hS, hw, hEq⟩
  have hmul : S * sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M I J)) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * evalSoS1 terms I J)) := by
    rw [← sumRows1_mul_left]
    apply sumRows1_congr; intro I hI
    rw [← sumRows1_mul_left]
    apply sumRows1_congr; intro J hJ
    rw [← hEq I J hI hJ]; ac_rfl
  rw [evalSoS1_quad] at hmul
  have hnn : ∀ (L : List (Int × (Row1 → Int))), (∀ t ∈ L, 0 ≤ t.1) →
      0 ≤ (L.map (fun t => t.1 * (sumRows1 N (fun I => v I * t.2 I) * sumRows1 N (fun I => v I * t.2 I)))).sum := by
    intro L; induction L with
    | nil => intro _; exact Int.le_refl (0 : Int)
    | cons a as ih =>
      intro hL; simp only [List.map_cons, List.sum_cons]
      have h1 := Int.mul_nonneg (hL a (List.Mem.head as)) (Lasserre2Cert.sq_nonneg (sumRows1 N (fun I => v I * a.2 I)))
      have h2 := ih (fun t ht => hL t (List.Mem.tail a ht))
      omega
  have hprod : 0 ≤ S * sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M I J)) := hmul ▸ hnn terms hw
  by_cases hq : 0 ≤ sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M I J))
  · exact hq
  · exfalso
    have hneg : 0 < - sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M I J)) := by omega
    have hp := Int.mul_pos hS hneg
    rw [Int.mul_neg] at hp; omega

theorem HasSoS2_congr {N : Nat} {M1 M2 : Row2 → Row2 → Int}
    (heq : ∀ I J, I.valid N → J.valid N → M1 I J = M2 I J) (h : HasSoS2 N M1) : HasSoS2 N M2 := by
  rcases h with ⟨S, terms, hS, hw, hM⟩
  exact ⟨S, terms, hS, hw, fun I J hI hJ => by rw [← heq I J hI hJ]; exact hM I J hI hJ⟩

theorem HasSoS1_congr {N : Nat} {M1 M2 : Row1 → Row1 → Int}
    (heq : ∀ I J, I.valid N → J.valid N → M1 I J = M2 I J) (h : HasSoS1 N M1) : HasSoS1 N M2 := by
  rcases h with ⟨S, terms, hS, hw, hM⟩
  exact ⟨S, terms, hS, hw, fun I J hI hJ => by rw [← heq I J hI hJ]; exact hM I J hI hJ⟩

theorem HasSoS2_add {N : Nat} {M1 M2 : Row2 → Row2 → Int}
    (h1 : HasSoS2 N M1) (h2 : HasSoS2 N M2) : HasSoS2 N (fun I J => M1 I J + M2 I J) := by
  rcases h1 with ⟨S1, t1, hS1, hw1, hE1⟩
  rcases h2 with ⟨S2, t2, hS2, hw2, hE2⟩
  refine ⟨S1 * S2, t1.map (fun t => (S2 * t.1, t.2)) ++ t2.map (fun t => (S1 * t.1, t.2)),
    Int.mul_pos hS1 hS2, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · rcases List.mem_map.mp h with ⟨u, hu, rfl⟩; exact Int.mul_nonneg (Int.le_of_lt hS2) (hw1 u hu)
    · rcases List.mem_map.mp h with ⟨u, hu, rfl⟩; exact Int.mul_nonneg (Int.le_of_lt hS1) (hw2 u hu)
  · intro I J hI hJ
    unfold evalSoS2
    rw [List.map_append, list_sum_append, List.map_map, List.map_map]
    have hm1 : (t1.map ((fun t : Int × (Row2 → Int) => t.1 * t.2 I * t.2 J) ∘ fun t => (S2 * t.1, t.2))).sum =
        S2 * evalSoS2 t1 I J := by
      unfold evalSoS2; rw [← list_sum_mul_left_int, List.map_map]
      congr 1; exact List.map_congr_left (fun t _ => by dsimp only [Function.comp]; ac_rfl)
    have hm2 : (t2.map ((fun t : Int × (Row2 → Int) => t.1 * t.2 I * t.2 J) ∘ fun t => (S1 * t.1, t.2))).sum =
        S1 * evalSoS2 t2 I J := by
      unfold evalSoS2; rw [← list_sum_mul_left_int, List.map_map]
      congr 1; exact List.map_congr_left (fun t _ => by dsimp only [Function.comp]; ac_rfl)
    rw [hm1, hm2, ← hE1 I J hI hJ, ← hE2 I J hI hJ, Int.mul_add]
    have a1 : S1 * S2 * M1 I J = S2 * (S1 * M1 I J) := by ac_rfl
    have a2 : S1 * S2 * M2 I J = S1 * (S2 * M2 I J) := by ac_rfl
    omega

theorem HasSoS1_add {N : Nat} {M1 M2 : Row1 → Row1 → Int}
    (h1 : HasSoS1 N M1) (h2 : HasSoS1 N M2) : HasSoS1 N (fun I J => M1 I J + M2 I J) := by
  rcases h1 with ⟨S1, t1, hS1, hw1, hE1⟩
  rcases h2 with ⟨S2, t2, hS2, hw2, hE2⟩
  refine ⟨S1 * S2, t1.map (fun t => (S2 * t.1, t.2)) ++ t2.map (fun t => (S1 * t.1, t.2)),
    Int.mul_pos hS1 hS2, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · rcases List.mem_map.mp h with ⟨u, hu, rfl⟩; exact Int.mul_nonneg (Int.le_of_lt hS2) (hw1 u hu)
    · rcases List.mem_map.mp h with ⟨u, hu, rfl⟩; exact Int.mul_nonneg (Int.le_of_lt hS1) (hw2 u hu)
  · intro I J hI hJ
    unfold evalSoS1
    rw [List.map_append, list_sum_append, List.map_map, List.map_map]
    have hm1 : (t1.map ((fun t : Int × (Row1 → Int) => t.1 * t.2 I * t.2 J) ∘ fun t => (S2 * t.1, t.2))).sum =
        S2 * evalSoS1 t1 I J := by
      unfold evalSoS1; rw [← list_sum_mul_left_int, List.map_map]
      congr 1; exact List.map_congr_left (fun t _ => by dsimp only [Function.comp]; ac_rfl)
    have hm2 : (t2.map ((fun t : Int × (Row1 → Int) => t.1 * t.2 I * t.2 J) ∘ fun t => (S1 * t.1, t.2))).sum =
        S1 * evalSoS1 t2 I J := by
      unfold evalSoS1; rw [← list_sum_mul_left_int, List.map_map]
      congr 1; exact List.map_congr_left (fun t _ => by dsimp only [Function.comp]; ac_rfl)
    rw [hm1, hm2, ← hE1 I J hI hJ, ← hE2 I J hI hJ, Int.mul_add]
    have a1 : S1 * S2 * M1 I J = S2 * (S1 * M1 I J) := by ac_rfl
    have a2 : S1 * S2 * M2 I J = S1 * (S2 * M2 I J) := by ac_rfl
    omega

theorem HasSoS2_pullback {N1 N2 : Nat} {π : Row2 → Row2} (hπ : ∀ I, I.valid N1 → (π I).valid N2)
    {M : Row2 → Row2 → Int} (h : HasSoS2 N2 M) : HasSoS2 N1 (fun I J => M (π I) (π J)) := by
  rcases h with ⟨S, terms, hS, hw, hE⟩
  refine ⟨S, terms.map (fun t => (t.1, fun I => t.2 (π I))), hS, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩; exact hw u hu
  · intro I J hI hJ
    rw [hE (π I) (π J) (hπ I hI) (hπ J hJ)]
    unfold evalSoS2; rw [List.map_map]; rfl

theorem HasSoS1_pullback {N1 N2 : Nat} {π : Row1 → Row1} (hπ : ∀ I, I.valid N1 → (π I).valid N2)
    {M : Row1 → Row1 → Int} (h : HasSoS1 N2 M) : HasSoS1 N1 (fun I J => M (π I) (π J)) := by
  rcases h with ⟨S, terms, hS, hw, hE⟩
  refine ⟨S, terms.map (fun t => (t.1, fun I => t.2 (π I))), hS, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩; exact hw u hu
  · intro I J hI hJ
    rw [hE (π I) (π J) (hπ I hI) (hπ J hJ)]
    unfold evalSoS1; rw [List.map_map]; rfl

/-- **CONSTRUCTIVE KRONECKER PRODUCT ON `Row2`**:
    Product of two finite SoS matrices is a finite SoS matrix (ZERO eigenvalues, ZERO Mathlib!). -/
theorem HasSoS2_mul {N : Nat} {M1 M2 : Row2 → Row2 → Int}
    (h1 : HasSoS2 N M1) (h2 : HasSoS2 N M2) : HasSoS2 N (fun I J => M1 I J * M2 I J) := by
  rcases h1 with ⟨S1, t1, hS1, hw1, hE1⟩
  rcases h2 with ⟨S2, t2, hS2, hw2, hE2⟩
  let terms := t1.flatMap (fun a => t2.map (fun b => (a.1 * b.1, fun I => a.2 I * b.2 I)))
  refine ⟨S1 * S2, terms, Int.mul_pos hS1 hS2, ?_, ?_⟩
  · intro t ht
    rcases List.mem_flatMap.mp ht with ⟨a, ha, htb⟩
    rcases List.mem_map.mp htb with ⟨b, hb, rfl⟩
    exact Int.mul_nonneg (hw1 a ha) (hw2 b hb)
  · intro I J hI hJ
    have hlhs : S1 * S2 * (M1 I J * M2 I J) = (S1 * M1 I J) * (S2 * M2 I J) := by ac_rfl
    rw [hlhs, hE1 I J hI hJ, hE2 I J hI hJ]
    clear hE1 hE2 hlhs hS1 hS2 hw1 hw2
    dsimp only [terms]
    induction t1 with
    | nil => simp [evalSoS2]
    | cons a as ih =>
      simp only [List.flatMap_cons, evalSoS2, List.map_cons, List.sum_cons, List.map_append, list_sum_append, Int.add_mul] at ih ⊢
      rw [← ih]
      congr 1
      rw [List.map_map, ← list_sum_mul_left_int, List.map_map]
      congr 1; exact List.map_congr_left (fun b _ => by dsimp only [Function.comp]; ac_rfl)

/-- **CONSTRUCTIVE KRONECKER PRODUCT ON `Row1`** (exact counterpart for Order-1 localizing matrices!). -/
theorem HasSoS1_mul {N : Nat} {M1 M2 : Row1 → Row1 → Int}
    (h1 : HasSoS1 N M1) (h2 : HasSoS1 N M2) : HasSoS1 N (fun I J => M1 I J * M2 I J) := by
  rcases h1 with ⟨S1, t1, hS1, hw1, hE1⟩
  rcases h2 with ⟨S2, t2, hS2, hw2, hE2⟩
  let terms := t1.flatMap (fun a => t2.map (fun b => (a.1 * b.1, fun I => a.2 I * b.2 I)))
  refine ⟨S1 * S2, terms, Int.mul_pos hS1 hS2, ?_, ?_⟩
  · intro t ht
    rcases List.mem_flatMap.mp ht with ⟨a, ha, htb⟩
    rcases List.mem_map.mp htb with ⟨b, hb, rfl⟩
    exact Int.mul_nonneg (hw1 a ha) (hw2 b hb)
  · intro I J hI hJ
    have hlhs : S1 * S2 * (M1 I J * M2 I J) = (S1 * M1 I J) * (S2 * M2 I J) := by ac_rfl
    rw [hlhs, hE1 I J hI hJ, hE2 I J hI hJ]
    clear hE1 hE2 hlhs hS1 hS2 hw1 hw2
    dsimp only [terms]
    induction t1 with
    | nil => simp [evalSoS1]
    | cons a as ih =>
      simp only [List.flatMap_cons, evalSoS1, List.map_cons, List.sum_cons, List.map_append, list_sum_append, Int.add_mul] at ih ⊢
      rw [← ih]
      congr 1
      rw [List.map_map, ← list_sum_mul_left_int, List.map_map]
      congr 1; exact List.map_congr_left (fun b _ => by dsimp only [Function.comp]; ac_rfl)

/-- Restrict `M_2(μ)` to `M_1(μ)` (Order-1 principal submatrix). -/
theorem HasSoS1_restrict_M2 {N : Nat} {μ : Supp4 → Int}
    (h : HasSoS2 N (fun I J => μ (unionRow2 I J))) :
    HasSoS1 N (fun I J => μ (unionRow2 (unionRow1ToRow2 I J) .empty)) := by
  rcases h with ⟨S, terms, hS, hw, hE⟩
  refine ⟨S, terms.map (fun t => (t.1, fun I => t.2 I.toRow2)), hS, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩; exact hw u hu
  · intro I J hI hJ
    dsimp only at hE ⊢
    rw [unionRow2_row1_eq hI hJ, hE I.toRow2 J.toRow2 (by cases I <;> exact hI) (by cases J <;> exact hJ)]
    unfold evalSoS2 evalSoS1; rw [List.map_map]; rfl

/-- Single-variable localizing matrix `M_1(x_a μ)` extracted from `M_2(μ)`! -/
theorem HasSoS1_mul_x_of_M2 {N a : Nat} (ha : a < N) {μ : Supp4 → Int}
    (h : HasSoS2 N (fun I J => μ (unionRow2 I J))) :
    HasSoS1 N (fun I J => μ (unionRow2 (unionRow1ToRow2 I J) (.one a))) := by
  rcases h with ⟨S, terms, hS, hw, hE⟩
  refine ⟨S, terms.map (fun t => (t.1, fun I => t.2 (unionRow1ToRow2 I (.one a)))), hS, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩; exact hw u hu
  · intro I J hI hJ
    dsimp only at hE ⊢
    rw [unionRow2_row1_insert hI hJ ha,
        hE (unionRow1ToRow2 I (.one a)) (unionRow1ToRow2 J (.one a))
           (unionRow1ToRow2_valid hI ha) (unionRow1ToRow2_valid hJ ha)]
    unfold evalSoS2 evalSoS1; rw [List.map_map]; rfl

/-- Complementary single-variable localizing matrix `M_1((1 - x_a) μ)` extracted from `M_2(μ)`! -/
theorem HasSoS1_mul_one_sub_x_of_M2 {N a : Nat} (ha : a < N) {μ : Supp4 → Int}
    (h : HasSoS2 N (fun I J => μ (unionRow2 I J))) :
    HasSoS1 N (fun I J => μ (unionRow2 (unionRow1ToRow2 I J) .empty) -
                          μ (unionRow2 (unionRow1ToRow2 I J) (.one a))) := by
  rcases h with ⟨S, terms, hS, hw, hE⟩
  refine ⟨S, terms.map (fun t => (t.1, fun I => t.2 I.toRow2 - t.2 (unionRow1ToRow2 I (.one a)))), hS, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩; exact hw u hu
  · intro I J hI hJ
    dsimp only at hE ⊢
    have hI2 : I.toRow2.valid N := by cases I <;> exact hI
    have hJ2 : J.toRow2.valid N := by cases J <;> exact hJ
    have hIa := unionRow1ToRow2_valid hI (show Row1.valid N (.one a) from ha)
    have hJa := unionRow1ToRow2_valid hJ (show Row1.valid N (.one a) from ha)
    have h1 := hE I.toRow2 J.toRow2 hI2 hJ2
    have h2 := hE (unionRow1ToRow2 I (.one a)) J.toRow2 hIa hJ2
    have h3 := hE I.toRow2 (unionRow1ToRow2 J (.one a)) hI2 hJa
    have h4 := hE (unionRow1ToRow2 I (.one a)) (unionRow1ToRow2 J (.one a)) hIa hJa
    rw [← unionRow2_row1_eq hI hJ] at h1
    rw [← unionRow2_row1_insert_left hI hJ ha] at h2
    rw [← unionRow2_row1_insert_right hI hJ ha] at h3
    rw [← unionRow2_row1_insert hI hJ ha] at h4
    have hdiff : evalSoS1 (terms.map (fun t => (t.1, fun K => t.2 K.toRow2 - t.2 (unionRow1ToRow2 K (.one a))))) I J =
        evalSoS2 terms I.toRow2 J.toRow2
        - evalSoS2 terms (unionRow1ToRow2 I (.one a)) J.toRow2
        - evalSoS2 terms I.toRow2 (unionRow1ToRow2 J (.one a))
        + evalSoS2 terms (unionRow1ToRow2 I (.one a)) (unionRow1ToRow2 J (.one a)) := by
      clear h1 h2 h3 h4 hE hS hw
      induction terms with
      | nil => simp [evalSoS1, evalSoS2]
      | cons t ts ih =>
        simp only [List.map_cons, evalSoS1, evalSoS2, List.sum_cons] at ih ⊢
        generalize t.1 = w; generalize t.2 I.toRow2 = a1; generalize t.2 (unionRow1ToRow2 I (.one a)) = a2
        generalize t.2 J.toRow2 = b1; generalize t.2 (unionRow1ToRow2 J (.one a)) = b2
        have hexp : w * (a1 - a2) * (b1 - b2) = w * a1 * b1 - w * a2 * b1 - w * a1 * b2 + w * a2 * b2 := by
          simp only [Int.mul_sub, Int.sub_mul]; omega
        omega
    rw [hdiff, ← h1, ← h2, ← h3, ← h4, Int.mul_sub]; omega

/-- Helper: convert a `sumRange K` of rank-1 squares into `HasSoS2` (`S = 1`). -/
theorem HasSoS2_of_sumRange {N : Nat} (K : Nat) (w : Nat → Int) (L : Nat → Row2 → Int)
    (hw : ∀ k, k < K → 0 ≤ w k) :
    HasSoS2 N (fun I J => sumRange K (fun k => w k * L k I * L k J)) := by
  refine ⟨1, (List.range K).map (fun k => (w k, L k)), by decide, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨k, hk, rfl⟩; exact hw k (List.mem_range.mp hk)
  · intro I J _ _
    dsimp only; rw [Int.one_mul]; unfold evalSoS2
    clear hw
    induction K with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [sumRange_succ, List.range_succ, List.map_append, List.map_append, list_sum_append, ih]
      simp

/-- Helper: convert a `sumRange K` of rank-1 squares on `Row1` into `HasSoS1` (`S = 1`). -/
theorem HasSoS1_of_sumRange {N : Nat} (K : Nat) (w : Nat → Int) (L : Nat → Row1 → Int)
    (hw : ∀ k, k < K → 0 ≤ w k) :
    HasSoS1 N (fun I J => sumRange K (fun k => w k * L k I * L k J)) := by
  refine ⟨1, (List.range K).map (fun k => (w k, L k)), by decide, ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨k, hk, rfl⟩; exact hw k (List.mem_range.mp hk)
  · intro I J _ _
    dsimp only; rw [Int.one_mul]; unfold evalSoS1
    clear hw
    induction K with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [sumRange_succ, List.range_succ, List.map_append, List.map_append, list_sum_append, ih]
      simp

/-- Helper: single rank-1 square on `Row2` has `HasSoS2`. -/
theorem HasSoS2_single {N : Nat} (w : Int) (hw : 0 ≤ w) (L : Row2 → Int) :
    HasSoS2 N (fun I J => w * L I * L J) :=
  ⟨1, [(w, L)], by decide, fun _ h => by simp at h; subst h; exact hw, fun _ _ _ _ => by simp [evalSoS2]⟩

/-- Helper: single rank-1 square on `Row1` has `HasSoS1`. -/
theorem HasSoS1_single {N : Nat} (w : Int) (hw : 0 ≤ w) (L : Row1 → Int) :
    HasSoS1 N (fun I J => w * L I * L J) :=
  ⟨1, [(w, L)], by decide, fun _ h => by simp at h; subst h; exact hw, fun _ _ _ _ => by simp [evalSoS1]⟩

/-- **POLARIZATION LEMMA ON `Row1`**: If two symmetric matrices on `Row1` agree on every vector `v`,
    they agree entrywise! Allows instant conversion of quadratic SoS identities into `HasSoS1`. -/
theorem eq_of_quad1_eq {N : Nat} {M1 M2 : Row1 → Row1 → Int}
    (hs1 : ∀ I J, I.valid N → J.valid N → M1 I J = M1 J I)
    (hs2 : ∀ I J, I.valid N → J.valid N → M2 I J = M2 J I)
    (hq : ∀ v : Row1 → Int,
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M1 I J)) =
      sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * M2 I J)))
    {I J : Row1} (hI : I.valid N) (hJ : J.valid N) : M1 I J = M2 I J := by
  have heval1 : ∀ (M : Row1 → Row1 → Int) (A : Row1), A.valid N →
      sumRows1 N (fun K => (if K = A then (1 : Int) else 0) * M K A) = M A A := by
    intro M A hA; cases A with
    | empty =>
      unfold sumRows1; simp only [↓reduceIte, Int.one_mul]
      rw [sumRange_eq_zero (fun i _ => by simp), Int.add_zero]
    | one a =>
      have hne : Row1.empty ≠ Row1.one a := fun h => by cases h
      unfold sumRows1; simp only [hne, ↓reduceIte, Int.zero_mul, Int.zero_add]
      have hc : ∀ i, i < N → (if Row1.one i = Row1.one a then (1 : Int) else 0) * M (.one i) (.one a) =
          if i = a then M (.one i) (.one a) else 0 := fun i _ => by
        by_cases h : i = a; subst h; simp; simp [h]
      rw [sumRange_congr hc, sumRange_single hA]
  have hunit : ∀ (M : Row1 → Row1 → Int) (A : Row1), A.valid N →
      sumRows1 N (fun K => sumRows1 N (fun L =>
        (if K = A then (1 : Int) else 0) * (if L = A then 1 else 0) * M K L)) = M A A := by
    intro M A hA
    have hinner : ∀ K, K.valid N →
        sumRows1 N (fun L => (if K = A then (1 : Int) else 0) * (if L = A then 1 else 0) * M K L) =
        (if K = A then 1 else 0) * M K A := fun K _ => by
      by_cases hK : K = A
      · rw [hK]
        have hc : ∀ L, L.valid N → (if A = A then (1 : Int) else 0) * (if L = A then 1 else 0) * M A L =
            (if L = A then 1 else 0) * M A L := fun L _ => by simp
        rw [sumRows1_congr hc, show (if A = A then (1 : Int) else 0) * M A A = M A A by simp]
        cases A with
        | empty =>
          unfold sumRows1; simp only [↓reduceIte, Int.one_mul]
          rw [sumRange_eq_zero (fun i _ => by simp), Int.add_zero]
        | one a =>
          have hne : Row1.empty ≠ Row1.one a := fun h => by cases h
          unfold sumRows1; simp only [hne, ↓reduceIte, Int.zero_mul, Int.zero_add]
          have hc2 : ∀ i, i < N → (if Row1.one i = Row1.one a then (1 : Int) else 0) * M (.one a) (.one i) =
              if i = a then M (.one a) (.one i) else 0 := fun i _ => by
            by_cases h : i = a; subst h; simp; simp [h]
          rw [sumRange_congr hc2, sumRange_single hA]
      · simp only [hK, ↓reduceIte, Int.zero_mul]
        unfold sumRows1; rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
    rw [sumRows1_congr hinner, heval1 M A hA]
  by_cases hIJ : I = J
  · subst hIJ
    have := hq (fun K => if K = I then 1 else 0)
    rw [hunit M1 I hI, hunit M2 I hI] at this; exact this
  · have hpair : ∀ (M : Row1 → Row1 → Int), (∀ A B, A.valid N → B.valid N → M A B = M B A) →
        sumRows1 N (fun K => sumRows1 N (fun L =>
          ((if K = I then (1 : Int) else 0) + (if K = J then 1 else 0)) *
          ((if L = I then 1 else 0) + (if L = J then 1 else 0)) * M K L)) =
        M I I + 2 * M I J + M J J := by
      intro M hsym
      have hsingle_row : ∀ (f : Row1 → Int) (A : Row1), A.valid N →
          sumRows1 N (fun K => (if K = A then (1 : Int) else 0) * f K) = f A := fun f A hA => by
        cases A with
        | empty =>
          unfold sumRows1; simp only [↓reduceIte, Int.one_mul]
          rw [sumRange_eq_zero (fun _ _ => by simp), Int.add_zero]
        | one a =>
          have hne : Row1.empty ≠ Row1.one a := fun h => by cases h
          unfold sumRows1; simp only [hne, ↓reduceIte, Int.zero_mul, Int.zero_add]
          have hc : ∀ i, i < N → (if Row1.one i = Row1.one a then (1 : Int) else 0) * f (.one i) =
              if i = a then f (.one i) else 0 := fun i _ => by by_cases h : i = a; subst h; simp; simp [h]
          rw [sumRange_congr hc, sumRange_single hA]
      have hinner : ∀ K, K.valid N →
          sumRows1 N (fun L => ((if K = I then (1 : Int) else 0) + (if K = J then 1 else 0)) *
            ((if L = I then 1 else 0) + (if L = J then 1 else 0)) * M K L) =
          ((if K = I then 1 else 0) + (if K = J then 1 else 0)) * (M K I + M K J) := fun K _ => by
        have h1 : ∀ L, L.valid N →
            ((if K = I then (1 : Int) else 0) + (if K = J then 1 else 0)) *
              ((if L = I then 1 else 0) + (if L = J then 1 else 0)) * M K L =
            ((if K = I then 1 else 0) + (if K = J then 1 else 0)) *
              (((if L = I then 1 else 0) * M K L) + ((if L = J then 1 else 0) * M K L)) := fun L _ => by
          rw [Int.mul_assoc ((if K = I then (1 : Int) else 0) + (if K = J then 1 else 0)),
              Int.add_mul (if L = I then (1 : Int) else 0)]
        rw [sumRows1_congr h1, sumRows1_mul_left, sumRows1_add,
            hsingle_row (fun L => M K L) I hI, hsingle_row (fun L => M K L) J hJ]
      rw [sumRows1_congr hinner]
      have h2 : ∀ K, K.valid N →
          ((if K = I then (1 : Int) else 0) + (if K = J then 1 else 0)) * (M K I + M K J) =
          (if K = I then 1 else 0) * (M K I + M K J) + (if K = J then 1 else 0) * (M K I + M K J) :=
        fun K _ => Int.add_mul _ _ _
      rw [sumRows1_congr h2, sumRows1_add, hsingle_row _ I hI, hsingle_row _ J hJ, hsym J I hJ hI]; omega
    have h1 := hq (fun K => (if K = I then 1 else 0) + (if K = J then 1 else 0))
    have hIeq := hq (fun K => if K = I then 1 else 0)
    have hJeq := hq (fun K => if K = J then 1 else 0)
    rw [hunit M1 I hI, hunit M2 I hI] at hIeq
    rw [hunit M1 J hJ, hunit M2 J hJ] at hJeq
    rw [hpair M1 hs1, hpair M2 hs2] at h1
    omega

/-- **CONSTRUCTIVE DIAGONAL-DOMINANCE AM-GM SoS ON `Row2` PAIRS (`S = 2`)**:
    Any symmetric pair-only matrix `R` (zero on `.empty` and `.one _`) satisfying
    `∑_{f ≠ e} |R(e, f)| ≤ R(e, e)` for every valid pair `e` admits `HasSoS2 N R` with `S = 2`! -/
theorem HasSoS2_pair_diag_dom {N : Nat} (R : Row2 → Row2 → Int)
    (hZeroE : ∀ J, R .empty J = 0)
    (hZero1 : ∀ i J, R (.one i) J = 0)
    (hSymm : ∀ I J, I.valid N → J.valid N → R I J = R J I)
    (hDom : ∀ a b, a < b → b < N →
      sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d))) ≤
      R (.two a b) (.two a b)) :
    HasSoS2 N R := by
  let allP : List (Nat × Nat) :=
    (List.range N).flatMap (fun b => (List.range b).map (fun a => (a, b)))
  have hmem_allP : ∀ p : Nat × Nat, p ∈ allP ↔ p.1 < p.2 ∧ p.2 < N := fun ⟨a, b⟩ => by
    dsimp only [allP]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨b', hb', a', ha', rfl, rfl⟩; exact ⟨ha', hb'⟩
    · rintro ⟨hab, hb⟩; exact ⟨b, hb, a, hab, rfl, rfl⟩
  have hsum_allP : ∀ f : Nat × Nat → Int, (allP.map f).sum = sumPairs N (fun a b => f (a, b)) := by
    intro f; dsimp only [allP]; unfold sumPairs
    have hfm : ∀ (M : Nat) (g : Nat → List (Nat × Nat)),
        ((List.range M).flatMap g |>.map f).sum = sumRange M (fun b => ((g b).map f).sum) := by
      intro M g; induction M with
      | zero => simp [sumRange]
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, list_sum_append, ih, sumRange_succ]
        simp
    rw [hfm]
    apply sumRange_congr; intro b _
    have hsumR2 : ∀ (M : Nat) (g : Nat → Int), ((List.range M).map g).sum = sumRange M g := fun M g => by
      induction M with
      | zero => simp [sumRange]
      | succ m ih => rw [List.range_succ, List.map_append, list_sum_append, ih, sumRange_succ]; simp
    rw [List.map_map, hsumR2]; rfl
  -- For each unordered pair of distinct pairs `(e, f)` (ordered as `(e, f)` in `allP × allP`),
  -- take weight `|R(e, f)| ≥ 0` and linear form `δ_e + sgn(R(e,f)) * δ_f`!
  -- Summing over ALL ordered `(e, f)` with `e ≠ f` gives:
  --   `∑_{e ≠ f} |R(e, f)| (δ_e + sgn(R(e,f)) δ_f)(I)(J)`
  --   At `(I=e, J=f)` (`e ≠ f`): term `(e, f)` gives `|R(e,f)|*sgn(R(e,f)) = R(e,f)`, and `(f, e)` gives `R(f,e) = R(e,f)` → `2 * R(e, f)`!
  --   At `(I=e, J=e)`: term `(e, f)` gives `|R(e,f)|`, and `(f, e)` gives `|R(f,e)| = |R(e,f)|` → `2 * ∑_{f ≠ e} |R(e, f)|`!
  -- Add diagonal slack `2 * (R(e, e) - ∑_{f ≠ e} |R(e, f)|) ≥ 0` on `δ_e` → EXACT `2 * R(I, J)`!
  let sgn (x : Int) : Int := if 0 ≤ x then 1 else -1
  have hsgn_mul : ∀ x : Int, ((Int.natAbs x : Int)) * sgn x = x := fun x => by
    dsimp only [sgn]; by_cases h : 0 ≤ x
    · simp only [h, ↓reduceIte, Int.mul_one]; omega
    · simp only [h, ↓reduceIte]; omega
  have hsgn_sq : ∀ x : Int, sgn x * sgn x = 1 := fun x => by dsimp only [sgn]; split <;> decide
  let edgeTerms : List (Int × (Row2 → Int)) :=
    allP.flatMap (fun p => allP.map (fun q =>
      if p = q then (0, fun _ => 0)
      else ((Int.natAbs (R (.two p.1 p.2) (.two q.1 q.2)) : Int),
            fun K => bInt (K = .two p.1 p.2) + sgn (R (.two p.1 p.2) (.two q.1 q.2)) * bInt (K = .two q.1 q.2))))
  let diagTerms : List (Int × (Row2 → Int)) :=
    allP.map (fun p =>
      (2 * (R (.two p.1 p.2) (.two p.1 p.2) -
            sumPairs N (fun c d => if p.1 = c ∧ p.2 = d then 0 else Int.natAbs (R (.two p.1 p.2) (.two c d)))),
       fun K => bInt (K = .two p.1 p.2)))
  refine ⟨2, edgeTerms ++ diagTerms, by decide, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with he | hd
    · rcases List.mem_flatMap.mp he with ⟨p, _, hq⟩
      rcases List.mem_map.mp hq with ⟨q, _, rfl⟩
      split
      · decide
      · exact Int.natCast_nonneg _
    · rcases List.mem_map.mp hd with ⟨p, hp, rfl⟩
      have hlt := (hmem_allP p).mp hp
      have hdom := hDom p.1 p.2 hlt.1 hlt.2
      omega
  · intro I J hI hJ
    unfold evalSoS2
    rw [List.map_append, list_sum_append]
    have hE_eval : (edgeTerms.map (fun t => t.1 * t.2 I * t.2 J)).sum =
        sumPairs N (fun a b => sumPairs N (fun c d =>
          if a = c ∧ b = d then 0
          else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (I = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (I = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d)))) := by
      dsimp only [edgeTerms]
      have hfm2 : ∀ (L : List (Nat × Nat)) (g : Nat × Nat → List (Int × (Row2 → Int))),
          ((L.flatMap g).map (fun t => t.1 * t.2 I * t.2 J)).sum =
          (L.map (fun p => ((g p).map (fun t => t.1 * t.2 I * t.2 J)).sum)).sum := by
        intro L g; induction L with
        | nil => simp
        | cons x xs ih => simp only [List.flatMap_cons, List.map_append, list_sum_append, List.map_cons, List.sum_cons, ih]
      rw [hfm2, hsum_allP]
      apply sumPairs_congr; intro a b hab hb
      rw [List.map_map, hsum_allP]
      apply sumPairs_congr; intro c d hcd hd
      dsimp only [Function.comp]
      by_cases he : a = c ∧ b = d
      · have hp : (a, b) = (c, d) := Prod.ext he.1 he.2
        simp [he]
      · have hp : (a, b) ≠ (c, d) := fun h => he ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        simp [he]
    have hD_eval : (diagTerms.map (fun t => t.1 * t.2 I * t.2 J)).sum =
        sumPairs N (fun a b =>
          2 * (R (.two a b) (.two a b) -
               sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
          bInt (I = .two a b) * bInt (J = .two a b)) := by
      dsimp only [diagTerms]; rw [List.map_map, hsum_allP]; rfl
    rw [hE_eval, hD_eval]
    have hpair_single : ∀ (a0 b0 : Nat), a0 < b0 → b0 < N → ∀ (f : Nat → Nat → Int),
        sumPairs N (fun a b => if a = a0 ∧ b = b0 then f a b else 0) = f a0 b0 := by
      intro a0 b0 hab hb f
      unfold sumPairs
      have hc : ∀ b, b < N → sumRange b (fun a => if a = a0 ∧ b = b0 then f a b else 0) =
          if b = b0 then f a0 b0 else 0 := fun b _ => by
        by_cases hbb : b = b0
        · subst hbb; simp only [↓reduceIte, and_true]
          exact sumRange_single hab (fun a => f a b)
        · simp only [hbb, and_false, ↓reduceIte]; exact sumRange_eq_zero (fun _ _ => rfl)
      rw [sumRange_congr hc, sumRange_single hb]
    have hzero_I : (∀ a b, a < b → b < N → I ≠ .two a b) →
        2 * R I J =
        sumPairs N (fun a b => sumPairs N (fun c d =>
          if a = c ∧ b = d then 0
          else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (I = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (I = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d)))) +
        sumPairs N (fun a b =>
          2 * (R (.two a b) (.two a b) -
               sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
          bInt (I = .two a b) * bInt (J = .two a b)) → True := fun _ _ => trivial
    cases I with
    | empty =>
      rw [hZeroE J, Int.mul_zero]
      have hz1 : sumPairs N (fun a b => sumPairs N (fun c d =>
          if a = c ∧ b = d then 0
          else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (Row2.empty = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.empty = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d)))) = 0 := by
        have h0 : ∀ a b, a < b → b < N → sumPairs N (fun c d =>
          if a = c ∧ b = d then 0
          else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (Row2.empty = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.empty = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d))) = 0 := fun a b _ _ => by
          have hc : ∀ c d, c < d → d < N → (if a = c ∧ b = d then 0 else
            (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (Row2.empty = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.empty = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d))) = 0 := fun c d _ _ => by
            split; rfl; simp [bInt]
          rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
        rw [sumPairs_congr h0]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
      have hz2 : sumPairs N (fun a b =>
          2 * (R (.two a b) (.two a b) -
               sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
          bInt (Row2.empty = .two a b) * bInt (J = .two a b)) = 0 := by
        have hc : ∀ a b, a < b → b < N → 2 * (R (.two a b) (.two a b) -
               sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
          bInt (Row2.empty = .two a b) * bInt (J = .two a b) = 0 := fun _ _ _ _ => by simp [bInt]
        rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
      rw [hz1, hz2]; rfl
    | one i =>
      rw [hZero1 i J, Int.mul_zero]
      have hz1 : sumPairs N (fun a b => sumPairs N (fun c d =>
          if a = c ∧ b = d then 0
          else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (Row2.one i = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.one i = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d)))) = 0 := by
        have h0 : ∀ a b, a < b → b < N → sumPairs N (fun c d =>
          if a = c ∧ b = d then 0
          else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (Row2.one i = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.one i = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d))) = 0 := fun a b _ _ => by
          have hc : ∀ c d, c < d → d < N → (if a = c ∧ b = d then 0 else
            (Int.natAbs (R (.two a b) (.two c d)) : Int) *
            (bInt (Row2.one i = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.one i = .two c d)) *
            (bInt (J = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (J = .two c d))) = 0 := fun c d _ _ => by
            split; rfl; simp [bInt]
          rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
        rw [sumPairs_congr h0]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
      have hz2 : sumPairs N (fun a b =>
          2 * (R (.two a b) (.two a b) -
               sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
          bInt (Row2.one i = .two a b) * bInt (J = .two a b)) = 0 := by
        have hc : ∀ a b, a < b → b < N → 2 * (R (.two a b) (.two a b) -
               sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
          bInt (Row2.one i = .two a b) * bInt (J = .two a b) = 0 := fun _ _ _ _ => by simp [bInt]
        rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
      rw [hz1, hz2]; rfl
    | two i1 i2 =>
      cases J with
      | empty =>
        rw [hSymm (.two i1 i2) .empty hI hJ, hZeroE, Int.mul_zero]
        have hz1 : sumPairs N (fun a b => sumPairs N (fun c d =>
            if a = c ∧ b = d then 0
            else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
              (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
              (bInt (Row2.empty = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.empty = .two c d)))) = 0 := by
          have h0 : ∀ a b, a < b → b < N → sumPairs N (fun c d =>
            if a = c ∧ b = d then 0
            else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
              (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
              (bInt (Row2.empty = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.empty = .two c d))) = 0 := fun a b _ _ => by
            have hc : ∀ c d, c < d → d < N → (if a = c ∧ b = d then 0 else
              (Int.natAbs (R (.two a b) (.two c d)) : Int) *
              (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
              (bInt (Row2.empty = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.empty = .two c d))) = 0 := fun c d _ _ => by
              split; rfl; simp [bInt]
            rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
          rw [sumPairs_congr h0]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
        have hz2 : sumPairs N (fun a b =>
            2 * (R (.two a b) (.two a b) -
                 sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
            bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.empty = .two a b)) = 0 := by
          have hc : ∀ a b, a < b → b < N → 2 * (R (.two a b) (.two a b) -
                 sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
            bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.empty = .two a b) = 0 := fun _ _ _ _ => by simp [bInt]
          rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
        rw [hz1, hz2]; rfl
      | one j =>
        rw [hSymm (.two i1 i2) (.one j) hI hJ, hZero1, Int.mul_zero]
        have hz1 : sumPairs N (fun a b => sumPairs N (fun c d =>
            if a = c ∧ b = d then 0
            else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
              (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
              (bInt (Row2.one j = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.one j = .two c d)))) = 0 := by
          have h0 : ∀ a b, a < b → b < N → sumPairs N (fun c d =>
            if a = c ∧ b = d then 0
            else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
              (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
              (bInt (Row2.one j = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.one j = .two c d))) = 0 := fun a b _ _ => by
            have hc : ∀ c d, c < d → d < N → (if a = c ∧ b = d then 0 else
              (Int.natAbs (R (.two a b) (.two c d)) : Int) *
              (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
              (bInt (Row2.one j = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.one j = .two c d))) = 0 := fun c d _ _ => by
              split; rfl; simp [bInt]
            rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
          rw [sumPairs_congr h0]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
        have hz2 : sumPairs N (fun a b =>
            2 * (R (.two a b) (.two a b) -
                 sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
            bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.one j = .two a b)) = 0 := by
          have hc : ∀ a b, a < b → b < N → 2 * (R (.two a b) (.two a b) -
                 sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
            bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.one j = .two a b) = 0 := fun _ _ _ _ => by simp [bInt]
          rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
        rw [hz1, hz2]; rfl
      | two j1 j2 =>
        by_cases hsame : i1 = j1 ∧ i2 = j2
        · rcases hsame with ⟨rfl, rfl⟩
          -- Diagonal `I = J = .two i1 i2`!
          have hD : sumPairs N (fun a b =>
              2 * (R (.two a b) (.two a b) -
                   sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
              bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.two i1 i2 = .two a b)) =
              2 * (R (.two i1 i2) (.two i1 i2) -
                   sumPairs N (fun c d => if i1 = c ∧ i2 = d then 0 else Int.natAbs (R (.two i1 i2) (.two c d)))) := by
            have hc : ∀ a b, a < b → b < N →
                2 * (R (.two a b) (.two a b) -
                     sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
                bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.two i1 i2 = .two a b) =
                if a = i1 ∧ b = i2 then
                  2 * (R (.two a b) (.two a b) -
                       sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d))))
                else 0 := fun a b _ _ => by
              by_cases h : a = i1 ∧ b = i2
              · rcases h with ⟨rfl, rfl⟩; simp [bInt]
              · have hne : Row2.two i1 i2 ≠ .two a b := fun he => h (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                rw [ite_eq_right h, bInt_neg hne]; omega
            rw [sumPairs_congr hc, hpair_single i1 i2 hI.1 hI.2]
          have hE : sumPairs N (fun a b => sumPairs N (fun c d =>
              if a = c ∧ b = d then 0
              else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)))) =
              2 * sumPairs N (fun c d => if i1 = c ∧ i2 = d then 0 else Int.natAbs (R (.two i1 i2) (.two c d))) := by
            have hrow : ∀ a b, a < b → b < N →
                sumPairs N (fun c d =>
                  if a = c ∧ b = d then 0
                  else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                    (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                    (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d))) =
                (if a = i1 ∧ b = i2 then
                  sumPairs N (fun c d => if i1 = c ∧ i2 = d then (0 : Int) else Int.natAbs (R (.two i1 i2) (.two c d)))
                 else (0 : Int)) +
                (if i1 = a ∧ i2 = b then (0 : Int) else Int.natAbs (R (.two i1 i2) (.two a b))) := by
              intro a b hab hb
              by_cases habi : a = i1 ∧ b = i2
              · rcases habi with ⟨rfl, rfl⟩
                have hc : ∀ c d, c < d → d < N →
                    (if a = c ∧ b = d then (0 : Int)
                     else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                       (bInt (Row2.two a b = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two a b = .two c d)) *
                       (bInt (Row2.two a b = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two a b = .two c d))) =
                    if a = c ∧ b = d then (0 : Int) else Int.natAbs (R (.two a b) (.two c d)) := by
                  intro c d _ _
                  by_cases hci : a = c ∧ b = d
                  · rcases hci with ⟨rfl, rfl⟩; simp
                  · have hne : Row2.two a b ≠ .two c d := fun he => hci (by injection he with h1 h2; exact ⟨h1, h2⟩)
                    rw [bInt_pos rfl, bInt_neg hne]
                    simp only [hci, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.mul_one]
                rw [sumPairs_congr hc]
                simp only [and_self, ↓reduceIte, Int.add_zero]
              · have hne_ab : Row2.two i1 i2 ≠ .two a b := fun he => habi (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                have hne_sym : ¬ (i1 = a ∧ i2 = b) := fun h => habi ⟨h.1.symm, h.2.symm⟩
                simp only [habi, hne_sym, ↓reduceIte, Int.zero_add]
                have hc : ∀ c d, c < d → d < N →
                    (if a = c ∧ b = d then 0
                     else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                       (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                       (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d))) =
                    if c = i1 ∧ d = i2 then (Int.natAbs (R (.two i1 i2) (.two a b)) : Int) else (0 : Int) := by
                  intro c d hcd hd
                  by_cases hci : c = i1 ∧ d = i2
                  · rcases hci with ⟨rfl, rfl⟩
                    rw [bInt_neg hne_ab, bInt_pos rfl]
                    simp only [and_self, habi, ↓reduceIte, Int.zero_add, Int.mul_one, Int.mul_assoc, hsgn_sq]
                    rw [hSymm (.two a b) (.two c d) ⟨hab, hb⟩ ⟨hcd, hd⟩]
                  · have hne_cd : Row2.two i1 i2 ≠ .two c d := fun he => hci (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                    simp only [hci, ↓reduceIte]; split; rfl
                    rw [bInt_neg hne_ab, bInt_neg hne_cd]; simp
                rw [sumPairs_congr hc, hpair_single i1 i2 hI.1 hI.2 (fun _ _ => (Int.natAbs (R (.two i1 i2) (.two a b)) : Int))]
            rw [sumPairs_congr hrow, sumPairs_add_fn,
                hpair_single i1 i2 hI.1 hI.2 (fun _ _ => sumPairs N (fun c d => if i1 = c ∧ i2 = d then (0 : Int) else Int.natAbs (R (.two i1 i2) (.two c d))))]
            omega
          rw [hE, hD]; omega
        · -- Off-diagonal `I = .two i1 i2 ≠ .two j1 j2 = J`!
          have hne_IJ : Row2.two i1 i2 ≠ .two j1 j2 := fun he => hsame (by injection he with h1 h2; exact ⟨h1, h2⟩)
          have hD : sumPairs N (fun a b =>
              2 * (R (.two a b) (.two a b) -
                   sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
              bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.two j1 j2 = .two a b)) = 0 := by
            have hc : ∀ a b, a < b → b < N →
                2 * (R (.two a b) (.two a b) -
                     sumPairs N (fun c d => if a = c ∧ b = d then 0 else Int.natAbs (R (.two a b) (.two c d)))) *
                bInt (Row2.two i1 i2 = .two a b) * bInt (Row2.two j1 j2 = .two a b) = 0 := fun a b _ _ => by
              by_cases h1 : Row2.two i1 i2 = .two a b
              · rw [bInt_neg (fun (h2 : Row2.two j1 j2 = .two a b) => hne_IJ (h1.trans h2.symm)), Int.mul_zero]
              · rw [bInt_neg h1, Int.mul_zero, Int.zero_mul]
            rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
          have hE : sumPairs N (fun a b => sumPairs N (fun c d =>
              if a = c ∧ b = d then 0
              else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                (bInt (Row2.two j1 j2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two j1 j2 = .two c d)))) =
              2 * R (.two i1 i2) (.two j1 j2) := by
            have hrow : ∀ a b, a < b → b < N →
                sumPairs N (fun c d =>
                  if a = c ∧ b = d then 0
                  else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                    (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                    (bInt (Row2.two j1 j2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two j1 j2 = .two c d))) =
                (if a = i1 ∧ b = i2 then R (.two i1 i2) (.two j1 j2) else 0) +
                (if a = j1 ∧ b = j2 then R (.two i1 i2) (.two j1 j2) else 0) := by
              intro a b hab hb
              by_cases hai : a = i1 ∧ b = i2
              · rcases hai with ⟨rfl, rfl⟩
                have hc : ∀ c d, c < d → d < N →
                    (if a = c ∧ b = d then 0
                     else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                       (bInt (Row2.two a b = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two a b = .two c d)) *
                       (bInt (Row2.two j1 j2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two j1 j2 = .two c d))) =
                    if c = j1 ∧ d = j2 then R (.two a b) (.two j1 j2) else 0 := by
                  intro c d hcd hd
                  by_cases hcj : c = j1 ∧ d = j2
                  · rcases hcj with ⟨rfl, rfl⟩
                    rw [bInt_pos rfl, bInt_neg hne_IJ, bInt_neg hne_IJ.symm, bInt_pos rfl]
                    simp only [and_self, hsame, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, hsgn_mul]
                  · have hne_jc : Row2.two j1 j2 ≠ .two c d := fun he => hcj (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                    simp only [hcj, ↓reduceIte]; split; rfl
                    rw [bInt_neg hne_IJ.symm, bInt_neg hne_jc]; simp
                rw [sumPairs_congr hc, hpair_single j1 j2 hJ.1 hJ.2 (fun _ _ => R (.two a b) (.two j1 j2))]
                simp only [and_self, hsame, ↓reduceIte, Int.add_zero]
              · by_cases haj : a = j1 ∧ b = j2
                · rcases haj with ⟨rfl, rfl⟩
                  have hc : ∀ c d, c < d → d < N →
                      (if a = c ∧ b = d then 0
                       else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                         (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                         (bInt (Row2.two a b = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two a b = .two c d))) =
                      if c = i1 ∧ d = i2 then R (.two i1 i2) (.two a b) else 0 := by
                    intro c d hcd hd
                    by_cases hci : c = i1 ∧ d = i2
                    · rcases hci with ⟨rfl, rfl⟩
                      rw [bInt_neg hne_IJ, bInt_pos rfl, bInt_pos rfl, bInt_neg hne_IJ.symm]
                      simp only [and_self, hai, ↓reduceIte, Int.zero_add, Int.mul_one, Int.mul_zero, Int.add_zero, hsgn_mul]
                      exact hSymm (.two a b) (.two c d) hJ hI
                    · have hne_ic : Row2.two i1 i2 ≠ .two c d := fun he => hci (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                      simp only [hci, ↓reduceIte]; split; rfl
                      rw [bInt_neg hne_IJ, bInt_neg hne_ic]; simp
                  rw [sumPairs_congr hc, hpair_single i1 i2 hI.1 hI.2 (fun _ _ => R (.two i1 i2) (.two a b))]
                  simp only [and_self, hai, ↓reduceIte, Int.zero_add]
                · simp only [hai, haj, ↓reduceIte, Int.add_zero]
                  have hne_ia : Row2.two i1 i2 ≠ .two a b := fun he => hai (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                  have hne_ja : Row2.two j1 j2 ≠ .two a b := fun he => haj (by injection he with h1 h2; exact ⟨h1.symm, h2.symm⟩)
                  have hc : ∀ c d, c < d → d < N →
                      (if a = c ∧ b = d then 0
                       else (Int.natAbs (R (.two a b) (.two c d)) : Int) *
                         (bInt (Row2.two i1 i2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two i1 i2 = .two c d)) *
                         (bInt (Row2.two j1 j2 = .two a b) + sgn (R (.two a b) (.two c d)) * bInt (Row2.two j1 j2 = .two c d))) = 0 := by
                    intro c d _ _; split; rfl
                    rw [bInt_neg hne_ia, bInt_neg hne_ja, Int.zero_add, Int.zero_add]
                    by_cases h1 : Row2.two i1 i2 = .two c d
                    · rw [bInt_neg (fun (h2 : Row2.two j1 j2 = .two c d) => hne_IJ (h1.trans h2.symm)), Int.mul_zero, Int.mul_zero]
                    · rw [bInt_neg h1, Int.mul_zero, Int.mul_zero, Int.zero_mul]
                  rw [sumPairs_congr hc]; unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
            rw [sumPairs_congr hrow, sumPairs_add_fn,
                hpair_single i1 i2 hI.1 hI.2 (fun _ _ => R (.two i1 i2) (.two j1 j2)),
                hpair_single j1 j2 hJ.1 hJ.2 (fun _ _ => R (.two i1 i2) (.two j1 j2))]; omega
          rw [hE, hD, Int.add_zero]

/-! ## Section 4. Full-Localizing SoS Structure `FeasibleL2LocSoS` & Monoidal Product Theorem -/

/-- Strengthened constructive Full-Localizing Order-2 Lasserre Feasibility with explicit finite SoS witnesses! -/
structure FeasibleL2LocSoS (G : OddAbelian) (D : Int) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = D
  nonneg : ∀ S : Supp4, 0 ≤ μ S
  ap3_zero : ∀ S : Supp4, S.valid G.N → G.hasAP3Supp4 S → μ S = 0
  moment_sos : HasSoS2 G.N (fun I J => μ (unionRow2 I J))
  loc1_sos : ∀ a b c : Nat, a < G.N → b < G.N → c < G.N → G.isAP3 a b c →
    HasSoS1 G.N (loc1Mat μ a b c)

/-- Every `FeasibleL2LocSoS` immediately implies literal `FeasibleL2LocPlus`! -/
theorem FeasibleL2LocSoS.toFeasibleL2LocPlus {G : OddAbelian} {D : Int} {μ : Supp4 → Int}
    (h : FeasibleL2LocSoS G D μ) : FeasibleL2LocPlus G D μ where
  D_pos := h.D_pos
  norm := h.norm
  nonneg := h.nonneg
  ap3_zero := h.ap3_zero
  psd := fun v => HasSoS2_nonneg_quad h.moment_sos v
  loc1_psd := fun a b c ha hb hc hap v => HasSoS1_nonneg_quad (h.loc1_sos a b c ha hb hc hap) v

/-- Tensor-product moment vector on `G1 × G2`: `μ_⊗(S) = μ1(π1(S)) * μ2(π2(S))`. -/
def tensorMu (G1 : OddAbelian) (μ1 μ2 : Supp4 → Int) (S : Supp4) : Int :=
  μ1 (projSupp4 (· % G1.N) S) * μ2 (projSupp4 (· / G1.N) S)

/-- Key algebraic dichotomy: any 3-AP in `G1 × G2` projects to a 3-AP in `G1` OR a 3-AP in `G2`! -/
theorem prodOdd_isAP3_dichotomy (G1 G2 : OddAbelian) {a b c : Nat}
    (ha : a < (prodOdd G1 G2).N) (hb : b < (prodOdd G1 G2).N) (hc : c < (prodOdd G1 G2).N)
    (hap : (prodOdd G1 G2).isAP3 a b c) :
    G1.isAP3 (a % G1.N) (b % G1.N) (c % G1.N) ∨ G2.isAP3 (a / G1.N) (b / G1.N) (c / G1.N) := by
  have ha1 := Nat.mod_lt a G1.N_pos; have hb1 := Nat.mod_lt b G1.N_pos; have hc1 := Nat.mod_lt c G1.N_pos
  have ha2 := Nat.div_lt_of_lt_mul ha; have hb2 := Nat.div_lt_of_lt_mul hb; have hc2 := Nat.div_lt_of_lt_mul hc
  have hsplit_eq : ∀ x y z, x < (prodOdd G1 G2).N → y < (prodOdd G1 G2).N → z < (prodOdd G1 G2).N →
      (prodOdd G1 G2).add x z = (prodOdd G1 G2).dbl y →
      G1.add (x % G1.N) (z % G1.N) = G1.dbl (y % G1.N) ∧ G2.add (x / G1.N) (z / G1.N) = G2.dbl (y / G1.N) := by
    intro x y z hx hy hz heq
    unfold OddAbelian.dbl prodOdd at heq; dsimp only at heq
    have h1 := G1.add_lt _ _ (Nat.mod_lt x G1.N_pos) (Nat.mod_lt z G1.N_pos)
    have h2 := G1.add_lt _ _ (Nat.mod_lt y G1.N_pos) (Nat.mod_lt y G1.N_pos)
    have hmod := congrArg (· % G1.N) heq
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2] at hmod
    have hdiv := congrArg (· / G1.N) heq
    rw [Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt h1, Nat.zero_add,
        Nat.add_mul_div_left _ _ G1.N_pos, Nat.div_eq_of_lt h2, Nat.zero_add] at hdiv
    exact ⟨hmod, hdiv⟩
  have hpair_eq : ∀ {G : OddAbelian} {x y z : Nat}, x < G.N → y < G.N → z < G.N →
      (G.add x z = G.dbl y ∨ G.add x y = G.dbl z ∨ G.add y z = G.dbl x) →
      (x = y ∨ x = z ∨ y = z) → x = y ∧ y = z := by
    intro G x y z hx hy hz heq hsame
    rcases heq with h | h | h
    · rcases hsame with rfl | rfl | rfl
      · exact ⟨rfl, (G.add_cancel_left hx hz hx h).symm⟩
      · have hxy : x = y := G.dbl_inj hx hy h; exact ⟨hxy, hxy.symm⟩
      · exact ⟨G.add_cancel_right hx hy hy h, rfl⟩
    · rcases hsame with rfl | rfl | rfl
      · have hxz : x = z := G.dbl_inj hx hz h; exact ⟨rfl, hxz⟩
      · have hyx := G.add_cancel_left hx hy hx h; exact ⟨hyx.symm, hyx⟩
      · exact ⟨G.add_cancel_right hx hz hz h, rfl⟩
    · rcases hsame with rfl | rfl | rfl
      · exact ⟨rfl, (G.add_cancel_left hx hz hx h).symm⟩
      · have hyx := G.add_cancel_right hy hx hx h; exact ⟨hyx.symm, hyx⟩
      · have hyx : y = x := G.dbl_inj hy hx h; exact ⟨hyx.symm, rfl⟩
  have heq12 :
      (G1.add (a % G1.N) (c % G1.N) = G1.dbl (b % G1.N) ∨
       G1.add (a % G1.N) (b % G1.N) = G1.dbl (c % G1.N) ∨
       G1.add (b % G1.N) (c % G1.N) = G1.dbl (a % G1.N)) ∧
      (G2.add (a / G1.N) (c / G1.N) = G2.dbl (b / G1.N) ∨
       G2.add (a / G1.N) (b / G1.N) = G2.dbl (c / G1.N) ∨
       G2.add (b / G1.N) (c / G1.N) = G2.dbl (a / G1.N)) := by
    rcases hap.2.2.2 with h | h | h
    · have ⟨h1, h2⟩ := hsplit_eq a b c ha hb hc h; exact ⟨Or.inl h1, Or.inl h2⟩
    · have ⟨h1, h2⟩ := hsplit_eq a c b ha hc hb h; exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inl h2)⟩
    · have ⟨h1, h2⟩ := hsplit_eq b a c hb ha hc h; exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inr h2)⟩
  by_cases h1eq : a % G1.N = b % G1.N ∨ a % G1.N = c % G1.N ∨ b % G1.N = c % G1.N
  · have ⟨hab1, hbc1⟩ := hpair_eq ha1 hb1 hc1 heq12.1 h1eq
    have hac1 : a % G1.N = c % G1.N := hab1.trans hbc1
    have hdiv_ne : ∀ x y, x ≠ y → x % G1.N = y % G1.N → x / G1.N ≠ y / G1.N := fun x y hxy hm hd => by
      have hx := Nat.div_add_mod x G1.N; have hy := Nat.div_add_mod y G1.N
      rw [hm, hd] at hx; exact hxy (by omega)
    exact Or.inr ⟨hdiv_ne a b hap.1 hab1, hdiv_ne a c hap.2.1 hac1, hdiv_ne b c hap.2.2.1 hbc1, heq12.2⟩
  · exact Or.inl ⟨fun e => h1eq (Or.inl e), fun e => h1eq (Or.inr (Or.inl e)), fun e => h1eq (Or.inr (Or.inr e)), heq12.1⟩

/-- Helper: if `S` is a valid `Supp4` containing three elements `a, b, c` forming a 3-AP in `G`,
    then `S` satisfies `G.hasAP3Supp4 S`! -/
theorem hasAP3Supp4_of_mem_triple {G : OddAbelian} {S : Supp4} (hS : S.valid G.N)
    {a b c : Nat} (ha : S.mem a) (hb : S.mem b) (hc : S.mem c) (hap : G.isAP3 a b c) :
    G.hasAP3Supp4 S := by
  have hperm : ∀ x y z, x < G.N → y < G.N → z < G.N →
      (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
      x ≠ y → x ≠ z → y ≠ z → G.isAP3 x y z := by
    intro x y z hx hy hz h1 h2 h3 hxy hxz hyz
    refine ⟨hxy, hxz, hyz, ?_⟩
    have heq := hap.2.2.2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl
    all_goals try contradiction
    all_goals rcases heq with h | h | h
    all_goals (first
      | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
      | (rw [G.add_comm _ _ hx hy] at h; exact Or.inl h)
      | (rw [G.add_comm _ _ hx hz] at h; exact Or.inl h)
      | (rw [G.add_comm _ _ hy hz] at h; exact Or.inl h)
      | (rw [G.add_comm _ _ hy hx] at h; exact Or.inl h)
      | (rw [G.add_comm _ _ hz hx] at h; exact Or.inl h)
      | (rw [G.add_comm _ _ hz hy] at h; exact Or.inl h)
      | (rw [G.add_comm _ _ hx hy] at h; exact Or.inr (Or.inl h))
      | (rw [G.add_comm _ _ hx hz] at h; exact Or.inr (Or.inl h))
      | (rw [G.add_comm _ _ hy hz] at h; exact Or.inr (Or.inl h))
      | (rw [G.add_comm _ _ hy hx] at h; exact Or.inr (Or.inl h))
      | (rw [G.add_comm _ _ hz hx] at h; exact Or.inr (Or.inl h))
      | (rw [G.add_comm _ _ hz hy] at h; exact Or.inr (Or.inl h))
      | (rw [G.add_comm _ _ hx hy] at h; exact Or.inr (Or.inr h))
      | (rw [G.add_comm _ _ hx hz] at h; exact Or.inr (Or.inr h))
      | (rw [G.add_comm _ _ hy hz] at h; exact Or.inr (Or.inr h))
      | (rw [G.add_comm _ _ hy hx] at h; exact Or.inr (Or.inr h))
      | (rw [G.add_comm _ _ hz hx] at h; exact Or.inr (Or.inr h))
      | (rw [G.add_comm _ _ hz hy] at h; exact Or.inr (Or.inr h)))
  cases S with
  | s0 => cases ha
  | s1 u => dsimp only [Supp4.mem] at ha hb; exact absurd (ha.trans hb.symm) hap.1
  | s2 u v =>
    dsimp only [Supp4.mem] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    all_goals (first | exact absurd (ha.trans hb.symm) hap.1 | exact absurd (ha.trans hc.symm) hap.2.1 | exact absurd (hb.trans hc.symm) hap.2.2.1)
  | s3 u v w =>
    dsimp only [Supp4.valid] at hS
    have hu : u < G.N := Nat.lt_trans hS.1 (Nat.lt_trans hS.2.1 hS.2.2)
    have hv : v < G.N := Nat.lt_trans hS.2.1 hS.2.2
    have hw : w < G.N := hS.2.2
    have hnd : u ≠ v ∧ u ≠ w ∧ v ≠ w := ⟨by omega, by omega, by omega⟩
    dsimp only [Supp4.mem] at ha hb hc
    have hcov : (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) ∧ (w = a ∨ w = b ∨ w = c) := by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
      all_goals (first | exact absurd rfl hap.1 | exact absurd rfl hap.2.1 | exact absurd rfl hap.2.2.1 | exact ⟨by simp, by simp, by simp⟩)
    exact hperm u v w hu hv hw hcov.1 hcov.2.1 hcov.2.2 hnd.1 hnd.2.1 hnd.2.2
  | s4 u v w t =>
    dsimp only [Supp4.valid] at hS
    have hu : u < G.N := Nat.lt_trans hS.1 (Nat.lt_trans hS.2.1 (Nat.lt_trans hS.2.2.1 hS.2.2.2))
    have hv : v < G.N := Nat.lt_trans hS.2.1 (Nat.lt_trans hS.2.2.1 hS.2.2.2)
    have hw : w < G.N := Nat.lt_trans hS.2.2.1 hS.2.2.2
    have ht : t < G.N := hS.2.2.2
    dsimp only [Supp4.mem] at ha hb hc
    dsimp only [OddAbelian.hasAP3Supp4]
    have hab := hap.1; have hac := hap.2.1; have hbc := hap.2.2.1
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rcases hc with hc | hc | hc | hc
    all_goals (first
      | exact absurd (ha.trans hb.symm) hab
      | exact absurd (ha.trans hc.symm) hac
      | exact absurd (hb.trans hc.symm) hbc
      | exact Or.inl (hperm u v w hu hv hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      | exact Or.inr (Or.inl (hperm u v t hu hv ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
      | exact Or.inr (Or.inr (Or.inl (hperm u w t hu hw ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))
      | exact Or.inr (Or.inr (Or.inr (hperm v w t hv hw ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))

theorem projSupp4_valid {N1 N2 : Nat} {π : Nat → Nat} (hπ : ∀ x, x < N1 → π x < N2)
    {S : Supp4} (hS : S.valid N1) : (projSupp4 π S).valid N2 := by
  have hlt : ∀ z, (projSupp4 π S).mem z → z < N2 := fun z hz => by
    rcases (mem_projSupp4 π z S).mp hz with ⟨x, hx, rfl⟩
    cases S with
    | s0 => cases hx
    | s1 a => dsimp only [Supp4.mem] at hx; subst hx; exact hπ x hS
    | s2 a b =>
      dsimp only [Supp4.mem] at hx
      rcases hx with rfl | rfl; exact hπ x (Nat.lt_trans hS.1 hS.2); exact hπ x hS.2
    | s3 a b c =>
      dsimp only [Supp4.mem] at hx
      rcases hx with rfl | rfl | rfl
      · exact hπ x (Nat.lt_trans hS.1 (Nat.lt_trans hS.2.1 hS.2.2))
      · exact hπ x (Nat.lt_trans hS.2.1 hS.2.2)
      · exact hπ x hS.2.2
    | s4 a b c d =>
      dsimp only [Supp4.mem] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hπ x (Nat.lt_trans hS.1 (Nat.lt_trans hS.2.1 (Nat.lt_trans hS.2.2.1 hS.2.2.2)))
      · exact hπ x (Nat.lt_trans hS.2.1 (Nat.lt_trans hS.2.2.1 hS.2.2.2))
      · exact hπ x (Nat.lt_trans hS.2.2.1 hS.2.2.2)
      · exact hπ x hS.2.2.2
  have hsort := projSupp4_sorted π S
  generalize projSupp4 π S = T at hlt hsort
  cases T with
  | s0 => trivial
  | s1 a => exact hlt a rfl
  | s2 a b => exact ⟨hsort, hlt b (Or.inr rfl)⟩
  | s3 a b c => exact ⟨hsort.1, hsort.2, hlt c (Or.inr (Or.inr rfl))⟩
  | s4 a b c d => exact ⟨hsort.1, hsort.2.1, hsort.2.2, hlt d (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- **MONOIDAL DIRECT-PRODUCT CLOSURE THEOREM (`tensor_feasibleL2LocSoS`)**:
    For ANY two `OddAbelian` groups `G1, G2` admitting explicit full-localizing Order-2 SoS
    certificates `(D1, μ1)` and `(D2, μ2)`, their direct product `G1 × G2` admits an explicit
    full-localizing Order-2 SoS certificate `(D1 * D2, tensorMu G1 μ1 μ2)` with exact
    multiplicative objective `sumObj(μ1 ⊗ μ2) = sumObj(μ1) * sumObj(μ2)`! -/
theorem tensor_feasibleL2LocSoS {G1 G2 : OddAbelian} {D1 D2 : Int} {μ1 μ2 : Supp4 → Int}
    (h1 : FeasibleL2LocSoS G1 D1 μ1) (h2 : FeasibleL2LocSoS G2 D2 μ2) :
    FeasibleL2LocSoS (prodOdd G1 G2) (D1 * D2) (tensorMu G1 μ1 μ2) ∧
    sumObj (prodOdd G1 G2).N (tensorMu G1 μ1 μ2) = sumObj G1.N μ1 * sumObj G2.N μ2 := by
  let π1 : Nat → Nat := (· % G1.N)
  let π2 : Nat → Nat := (· / G1.N)
  have hπ1 : ∀ x, x < (prodOdd G1 G2).N → π1 x < G1.N := fun x _ => Nat.mod_lt x G1.N_pos
  have hπ2 : ∀ x, x < (prodOdd G1 G2).N → π2 x < G2.N := fun x hx => Nat.div_lt_of_lt_mul hx
  have hM2_eq : ∀ I J, I.valid (prodOdd G1 G2).N → J.valid (prodOdd G1 G2).N →
      tensorMu G1 μ1 μ2 (unionRow2 I J) =
      μ1 (unionRow2 (projRow2 π1 I) (projRow2 π1 J)) *
      μ2 (unionRow2 (projRow2 π2 I) (projRow2 π2 J)) := fun I J hI hJ => by
    unfold tensorMu
    rw [projSupp4_unionRow2 hπ1 hI hJ, projSupp4_unionRow2 hπ2 hI hJ]
  have hM2_sos : HasSoS2 (prodOdd G1 G2).N (fun I J => tensorMu G1 μ1 μ2 (unionRow2 I J)) :=
    HasSoS2_congr (fun I J hI hJ => (hM2_eq I J hI hJ).symm)
      (HasSoS2_mul
        (HasSoS2_pullback (fun I hI => projRow2_valid hπ1 hI) h1.moment_sos)
        (HasSoS2_pullback (fun I hI => projRow2_valid hπ2 hI) h2.moment_sos))
  have hloc_sos : ∀ a b c : Nat, a < (prodOdd G1 G2).N → b < (prodOdd G1 G2).N → c < (prodOdd G1 G2).N →
      (prodOdd G1 G2).isAP3 a b c → HasSoS1 (prodOdd G1 G2).N (loc1Mat (tensorMu G1 μ1 μ2) a b c) := by
    intro a b c ha hb hc hap
    have ha1 := hπ1 a ha; have hb1 := hπ1 b hb; have hc1 := hπ1 c hc
    have ha2 := hπ2 a ha; have hb2 := hπ2 b hb; have hc2 := hπ2 c hc
    have hloc_val : ∀ I J, I.valid (prodOdd G1 G2).N → J.valid (prodOdd G1 G2).N →
        loc1Mat (tensorMu G1 μ1 μ2) a b c I J =
        2 * (μ1 (unionRow2 (unionRow1ToRow2 (projRow1 π1 I) (projRow1 π1 J)) .empty) *
             μ2 (unionRow2 (unionRow1ToRow2 (projRow1 π2 I) (projRow1 π2 J)) .empty))
        - μ1 (unionRow2 (unionRow1ToRow2 (projRow1 π1 I) (projRow1 π1 J)) (.one (π1 a))) *
          μ2 (unionRow2 (unionRow1ToRow2 (projRow1 π2 I) (projRow1 π2 J)) (.one (π2 a)))
        - μ1 (unionRow2 (unionRow1ToRow2 (projRow1 π1 I) (projRow1 π1 J)) (.one (π1 b))) *
          μ2 (unionRow2 (unionRow1ToRow2 (projRow1 π2 I) (projRow1 π2 J)) (.one (π2 b)))
        - μ1 (unionRow2 (unionRow1ToRow2 (projRow1 π1 I) (projRow1 π1 J)) (.one (π1 c))) *
          μ2 (unionRow2 (unionRow1ToRow2 (projRow1 π2 I) (projRow1 π2 J)) (.one (π2 c))) := fun I J hI hJ => by
      unfold loc1Mat tensorMu; dsimp only
      have hU := unionRow1ToRow2_valid hI hJ
      have hE0 : Row2.valid (prodOdd G1 G2).N .empty := trivial
      have haR : Row2.valid (prodOdd G1 G2).N (.one a) := ha
      have hbR : Row2.valid (prodOdd G1 G2).N (.one b) := hb
      have hcR : Row2.valid (prodOdd G1 G2).N (.one c) := hc
      rw [projSupp4_unionRow2 hπ1 hU hE0, projSupp4_unionRow2 hπ2 hU hE0,
          projSupp4_unionRow2 hπ1 hU haR, projSupp4_unionRow2 hπ2 hU haR,
          projSupp4_unionRow2 hπ1 hU hbR, projSupp4_unionRow2 hπ2 hU hbR,
          projSupp4_unionRow2 hπ1 hU hcR, projSupp4_unionRow2 hπ2 hU hcR,
          projRow2_unionRow1ToRow2 hπ1 hI hJ, projRow2_unionRow1ToRow2 hπ2 hI hJ]; rfl
    rcases prodOdd_isAP3_dichotomy G1 G2 ha hb hc hap with hap1 | hap2
    · -- Case 1: `{π1 a, π1 b, π1 c}` is a 3-AP in `G1`!
      have hterm0 := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (h1.loc1_sos (π1 a) (π1 b) (π1 c) ha1 hb1 hc1 hap1))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_restrict_M2 h2.moment_sos))
      have htermA := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_mul_x_of_M2 ha1 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_mul_one_sub_x_of_M2 ha2 h2.moment_sos))
      have htermB := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_mul_x_of_M2 hb1 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_mul_one_sub_x_of_M2 hb2 h2.moment_sos))
      have htermC := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_mul_x_of_M2 hc1 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_mul_one_sub_x_of_M2 hc2 h2.moment_sos))
      refine HasSoS1_congr (fun I J hI hJ => ?_)
        (HasSoS1_add (HasSoS1_add (HasSoS1_add hterm0 htermA) htermB) htermC)
      rw [hloc_val I J hI hJ]; unfold loc1Mat; dsimp only
      have h2m : ∀ x y : Int, (2 * x) * y = 2 * (x * y) := fun x y => by ac_rfl
      simp only [Int.sub_mul, Int.mul_sub, h2m]; omega
    · -- Case 2: `{π2 a, π2 b, π2 c}` is a 3-AP in `G2`!
      have hterm0 := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_restrict_M2 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (h2.loc1_sos (π2 a) (π2 b) (π2 c) ha2 hb2 hc2 hap2))
      have htermA := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_mul_one_sub_x_of_M2 ha1 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_mul_x_of_M2 ha2 h2.moment_sos))
      have htermB := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_mul_one_sub_x_of_M2 hb1 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_mul_x_of_M2 hb2 h2.moment_sos))
      have htermC := HasSoS1_mul
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ1 hI) (HasSoS1_mul_one_sub_x_of_M2 hc1 h1.moment_sos))
        (HasSoS1_pullback (fun I hI => projRow1_valid hπ2 hI) (HasSoS1_mul_x_of_M2 hc2 h2.moment_sos))
      refine HasSoS1_congr (fun I J hI hJ => ?_)
        (HasSoS1_add (HasSoS1_add (HasSoS1_add hterm0 htermA) htermB) htermC)
      rw [hloc_val I J hI hJ]; unfold loc1Mat; dsimp only
      have h2m : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := fun x y => by ac_rfl
      simp only [Int.sub_mul, Int.mul_sub, h2m]; omega
  refine ⟨⟨Int.mul_pos h1.D_pos h2.D_pos, ?_, ?_, ?_, hM2_sos, hloc_sos⟩, ?_⟩
  · unfold tensorMu projSupp4; rw [h1.norm, h2.norm]
  · intro S; unfold tensorMu; exact Int.mul_nonneg (h1.nonneg _) (h2.nonneg _)
  · intro S hSv hAp
    have hkill : ∀ a b c, S.mem a → S.mem b → S.mem c →
        a < (prodOdd G1 G2).N → b < (prodOdd G1 G2).N → c < (prodOdd G1 G2).N →
        (prodOdd G1 G2).isAP3 a b c → tensorMu G1 μ1 μ2 S = 0 := by
      intro a b c ha hb hc haN hbN hcN hap
      unfold tensorMu
      rcases prodOdd_isAP3_dichotomy G1 G2 haN hbN hcN hap with hap1 | hap2
      · have hS1v := projSupp4_valid hπ1 hSv
        have hS1ap := hasAP3Supp4_of_mem_triple hS1v
          ((mem_projSupp4 π1 _ S).mpr ⟨a, ha, rfl⟩)
          ((mem_projSupp4 π1 _ S).mpr ⟨b, hb, rfl⟩)
          ((mem_projSupp4 π1 _ S).mpr ⟨c, hc, rfl⟩) hap1
        rw [h1.ap3_zero _ hS1v hS1ap, Int.zero_mul]
      · have hS2v := projSupp4_valid hπ2 hSv
        have hS2ap := hasAP3Supp4_of_mem_triple hS2v
          ((mem_projSupp4 π2 _ S).mpr ⟨a, ha, rfl⟩)
          ((mem_projSupp4 π2 _ S).mpr ⟨b, hb, rfl⟩)
          ((mem_projSupp4 π2 _ S).mpr ⟨c, hc, rfl⟩) hap2
        rw [h2.ap3_zero _ hS2v hS2ap, Int.mul_zero]
    cases S with
    | s0 | s1 _ | s2 _ _ => cases hAp
    | s3 a b c =>
      exact hkill a b c (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (Nat.lt_trans hSv.1 (Nat.lt_trans hSv.2.1 hSv.2.2)) (Nat.lt_trans hSv.2.1 hSv.2.2) hSv.2.2 hAp
    | s4 a b c d =>
      have ha : a < (prodOdd G1 G2).N := Nat.lt_trans hSv.1 (Nat.lt_trans hSv.2.1 (Nat.lt_trans hSv.2.2.1 hSv.2.2.2))
      have hb : b < (prodOdd G1 G2).N := Nat.lt_trans hSv.2.1 (Nat.lt_trans hSv.2.2.1 hSv.2.2.2)
      have hc : c < (prodOdd G1 G2).N := Nat.lt_trans hSv.2.2.1 hSv.2.2.2
      have hd : d < (prodOdd G1 G2).N := hSv.2.2.2
      rcases hAp with h | h | h | h
      · exact hkill a b c (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) ha hb hc h
      · exact hkill a b d (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) ha hb hd h
      · exact hkill a c d (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) ha hc hd h
      · exact hkill b c d (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hb hc hd h
  · -- Exact multiplicative objective: `∑_{x < N1*N2} μ1(x%N1) * μ2(x/N1) = (∑_{i<N1} μ1(i)) * (∑_{j<N2} μ2(j))`!
    unfold sumObj prodOdd tensorMu projSupp4; dsimp only
    have hprod_sum : ∀ (N2' : Nat),
        sumRange (G1.N * N2') (fun x => μ1 (.s1 (x % G1.N)) * μ2 (.s1 (x / G1.N))) =
        sumRange G1.N (fun i => μ1 (.s1 i)) * sumRange N2' (fun j => μ2 (.s1 j)) := by
      intro N2'; induction N2' with
      | zero => simp [sumRange]
      | succ k ih =>
        rw [Nat.mul_succ, sumRange_add, ih, sumRange_succ, Int.mul_add]
        congr 1
        have hc : ∀ i, i < G1.N →
            μ1 (.s1 ((G1.N * k + i) % G1.N)) * μ2 (.s1 ((G1.N * k + i) / G1.N)) =
            μ1 (.s1 i) * μ2 (.s1 k) := fun i hi => by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi,
              Nat.mul_add_div G1.N_pos, Nat.div_eq_of_lt hi, Nat.add_zero]
        rw [sumRange_congr hc, sumRange_mul_right]
    exact hprod_sum G2.N

/-! ## Section 5. Building Block A: `F_3^n` Full-Localizing SoS (`f3_feasibleL2LocSoS`, Density `1/3`) -/

/-- Helper: convert `sumTriples` of 3 line squares into `HasSoS2`. -/
private theorem HasSoS2_of_f3Lines (n : Nat) :
    HasSoS2 (3 ^ n) (fun I J =>
      3 * Lasserre2CapSetBarrier.sumTriples (3 ^ n) (fun x y z => if f3Third n x y = z then lineEntry x y z I J else 0)) := by
  let N := 3 ^ n
  let allT : List (Nat × Nat × Nat) :=
    (List.range N).flatMap (fun z =>
      (List.range z).flatMap (fun y =>
        (List.range y).map (fun x => (x, y, z))))
  let terms : List (Int × (Row2 → Int)) :=
    allT.flatMap (fun t =>
      let (x, y, z) := t
      if f3Third n x y = z then
        [(3, wCapLine1 x y z), (3, wCapLine2 x y z), (3, wCapLine3 x y z)]
      else [])
  refine ⟨1, terms, by decide, ?_, ?_⟩
  · intro u hu
    rcases List.mem_flatMap.mp hu with ⟨⟨x, y, z⟩, _, hmem⟩
    dsimp only at hmem; split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact show (0 : Int) ≤ 3 by decide
    · cases hmem
  · intro I J _ _
    dsimp only; rw [Int.one_mul]; unfold evalSoS2
    have hfm : ∀ {α : Type} (L : List α) (g : α → List (Int × (Row2 → Int))),
        ((L.flatMap g).map (fun t => t.1 * t.2 I * t.2 J)).sum =
        (L.map (fun a => ((g a).map (fun t => t.1 * t.2 I * t.2 J)).sum)).sum := by
      intro α L g; induction L with
      | nil => simp
      | cons a as ih => simp only [List.flatMap_cons, List.map_append, list_sum_append, List.map_cons, List.sum_cons, ih]
    have hsumR : ∀ (M : Nat) (f : Nat → Int), ((List.range M).map f).sum = sumRange M f := by
      intro M f; induction M with
      | zero => simp [sumRange]
      | succ m ih => rw [List.range_succ, List.map_append, list_sum_append, ih, sumRange_succ]; simp
    have hfmR : ∀ {α : Type} (M : Nat) (g : Nat → List α) (f : α → Int),
        (((List.range M).flatMap g).map f).sum = sumRange M (fun i => ((g i).map f).sum) := by
      intro α M g f; induction M with
      | zero => simp [sumRange]
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, list_sum_append, ih, sumRange_succ]; simp
    dsimp only [terms, allT]
    rw [hfm]
    rw [hfmR, ← Lasserre2CapSetBarrier.sumTriples_mul_left]
    unfold Lasserre2CapSetBarrier.sumTriples
    apply sumRange_congr; intro z _
    rw [hfmR]
    apply sumRange_congr; intro y _
    rw [List.map_map, hsumR]
    apply sumRange_congr; intro x _
    dsimp only [Function.comp]
    split
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, lineEntry, Int.mul_add, Int.mul_assoc]
      omega
    · simp

/-- **BUILDING BLOCK A (`f3_feasibleL2LocSoS`)**:
    For EVERY `n : Nat`, `F_3^n` admits an explicit constructive full-localizing Order-2 SoS
    certificate `FeasibleL2LocSoS (f3Group n) 162 (muCap n)` at density `1/3` (`3^n / 3`)! -/
theorem f3_feasibleL2LocSoS (n : Nat) :
    FeasibleL2LocSoS (f3Group n) 162 (muCap n) ∧
    3 * sumObj (f3Group n).N (muCap n) = (((f3Group n).N : Nat) : Int) * 162 := by
  let N := 3 ^ n
  have hM2_sos : HasSoS2 N (fun I J => muCap n (unionRow2 I J)) := by
    have h0 : HasSoS2 N (fun I J => 2 * wCap0 I * wCap0 J) := HasSoS2_single 2 (by decide) wCap0
    have h1 : HasSoS2 N (fun I J => sumRange N (fun z => 1 * wCap1 n z I * wCap1 n z J)) :=
      HasSoS2_of_sumRange N (fun _ => 1) (wCap1 n) (fun _ _ => by decide)
    have h2 : HasSoS2 N (fun I J => sumRange N (fun δ => 1 * wCapDiff n δ I * wCapDiff n δ J)) :=
      HasSoS2_of_sumRange N (fun _ => 1) (wCapDiff n) (fun _ _ => by decide)
    have h3 := HasSoS2_of_f3Lines n
    refine HasSoS2_congr (fun I J hI hJ => ?_) (HasSoS2_add (HasSoS2_add (HasSoS2_add h0 h1) h2) h3)
    rw [← qCapMat_eq_muCap hI hJ]
    unfold qCapMat
    simp only [Int.one_mul, Int.mul_assoc]
    rfl
  have hloc_sos : ∀ a b c : Nat, a < N → b < N → c < N → (f3Group n).isAP3 a b c →
      HasSoS1 N (loc1Mat (muCap n) a b c) := by
    intro a b c ha hb hc hap
    rcases (f3Group_isAP3_iff ha hb hc).mp hap with ⟨hab, _, _, hthird⟩
    subst hthird
    -- Convert `quadLoc1CapSOS n a b` into explicit `HasSoS1` via polarization!
    let c := f3Third n a b
    let d := f3Sub n b a
    let inP (x : Nat) : Prop := x = a ∨ x = b ∨ x = c
    let w0 : Row1 → Int := fun I => match I with | .empty => 9 | .one x => if inP x then 1 else 3
    let lP (x : Nat) : Row1 → Int := fun I => bInt (I = .one x)
    let lC (z : Nat) : Row1 → Int := fun I =>
      if inP z then 0 else
        bInt (I = .one z) + bInt (I = .one (f3Add n z d)) + bInt (I = .one (f3Sub n z d))
        + bInt (I = .one (f3Third n a z)) + bInt (I = .one (f3Third n b z)) + bInt (I = .one (f3Third n c z))
    let lD1 (z : Nat) : Row1 → Int := fun I =>
      if inP z then 0 else bInt (I = .one z) - bInt (I = .one (f3Add n z d))
    let lD2 (z : Nat) : Row1 → Int := fun I =>
      if inP z then 0 else bInt (I = .one z) - bInt (I = .one (f3Sub n z d))
    let lU (u : Nat) : Row1 → Int := fun I => if inP u then 0 else bInt (I = .one u)
    let terms : List (Int × (Row1 → Int)) :=
      [(2, w0), (12, lP a), (12, lP b), (12, lP c),
       (2, fun I => lP a I - lP b I), (2, fun I => lP a I - lP c I), (2, fun I => lP b I - lP c I)]
      ++ (List.range N).map (fun z => (1, lC z))
      ++ (List.range N).map (fun z => (3, lD1 z))
      ++ (List.range N).map (fun z => (3, lD2 z))
      ++ (List.range N).map (fun u => (18, lU u))
    have hdot_one : ∀ (v : Row1 → Int) (x : Nat), x < N →
        sumRows1 N (fun I => v I * bInt (I = .one x)) = v (.one x) := fun v x hx => by
      have hne : Row1.empty ≠ Row1.one x := fun h => by cases h
      unfold sumRows1; dsimp only
      rw [bInt_neg hne, Int.mul_zero, Int.zero_add]
      have hc' : ∀ i, i < N → v (.one i) * bInt (Row1.one i = .one x) = if i = x then v (.one i) else 0 :=
        fun i _ => by by_cases h : i = x; subst h; simp [bInt]; simp [bInt, h]
      rw [sumRange_congr hc', sumRange_single hx]
    have hsumR_map : ∀ (f : Nat → Int), ((List.range N).map f).sum = sumRange N f := by
      intro f; have hgen : ∀ M, ((List.range M).map f).sum = sumRange M f := fun M => by
        induction M with
        | zero => simp [sumRange]
        | succ m ih => rw [List.range_succ, List.map_append, list_sum_append, ih, sumRange_succ]; simp
      exact hgen N
    have hquad_eq : ∀ v : Row1 → Int,
        sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * loc1Mat (muCap n) a b c I J)) =
        sumRows1 N (fun I => sumRows1 N (fun J => v I * v J * evalSoS1 terms I J)) := by
      intro v
      rw [evalSoS1_quad]
      change quadLoc1 N (muCap n) a b c v = _
      rw [quadLoc1_muCap_eq_quadLoc1CapSOS n a b ha hb hab v]
      dsimp only [terms]
      simp only [List.map_append, list_sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero, List.map_map]
      rw [hsumR_map, hsumR_map, hsumR_map, hsumR_map]
      unfold quadLoc1CapSOS; dsimp only
      have hs0 : sumRows1 N (fun I => v I * w0 I) = sumRows1 N (fun I => w0 I * v I) :=
        sumRows1_congr (fun I _ => Int.mul_comm _ _)
      have hpa : sumRows1 N (fun I => v I * lP a I) = v (.one a) := hdot_one v a ha
      have hpb : sumRows1 N (fun I => v I * lP b I) = v (.one b) := hdot_one v b hb
      have hpc : sumRows1 N (fun I => v I * lP c I) = v (.one c) := hdot_one v c (f3Third_lt n a b)
      have hsub1 : ∀ x y, x < N → y < N →
          sumRows1 N (fun I => v I * (lP x I - lP y I)) = v (.one x) - v (.one y) := fun x y hx hy => by
        have hc' : ∀ I, I.valid N → v I * (lP x I - lP y I) = v I * lP x I + (- (v I * lP y I)) :=
          fun I _ => by rw [Int.mul_sub]; omega
        rw [sumRows1_congr hc', sumRows1_add, hdot_one v x hx]
        have hneg : sumRows1 N (fun I => - (v I * lP y I)) = - sumRows1 N (fun I => v I * lP y I) := by
          have : ∀ I, I.valid N → -(v I * lP y I) = (-1) * (v I * lP y I) := fun _ _ => by omega
          rw [sumRows1_congr this, sumRows1_mul_left]; omega
        rw [hneg, hdot_one v y hy]; omega
      have hT3 : sumRange N (fun z => (1 : Int) * (sumRows1 N (fun I => v I * lC z I) * sumRows1 N (fun I => v I * lC z I))) =
          sumRange N (fun z => if inP z then 0 else
            (v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
              + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z))) *
            (v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
              + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z)))) := by
        apply sumRange_congr; intro z hz; rw [Int.one_mul]
        by_cases hp : inP z
        · simp only [hp, ↓reduceIte, lC]
          have h0 : sumRows1 N (fun I => v I * (0 : Int)) = 0 := by
            rw [sumRows1_congr (fun I _ => Int.mul_zero _)]; unfold sumRows1; rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
          rw [h0]; rfl
        · simp only [hp, ↓reduceIte, lC]
          have hlin : sumRows1 N (fun I => v I *
              (bInt (I = .one z) + bInt (I = .one (f3Add n z d)) + bInt (I = .one (f3Sub n z d))
                + bInt (I = .one (f3Third n a z)) + bInt (I = .one (f3Third n b z)) + bInt (I = .one (f3Third n c z)))) =
              v (.one z) + v (.one (f3Add n z d)) + v (.one (f3Sub n z d))
              + v (.one (f3Third n a z)) + v (.one (f3Third n b z)) + v (.one (f3Third n c z)) := by
            simp only [Int.mul_add, sumRows1_add]
            rw [hdot_one v z hz, hdot_one v _ (f3Add_lt n z d), hdot_one v _ (f3Sub_lt n z d),
                hdot_one v _ (f3Third_lt n a z), hdot_one v _ (f3Third_lt n b z), hdot_one v _ (f3Third_lt n c z)]
          rw [hlin]
      have hT4 : sumRange N (fun z => (3 : Int) * (sumRows1 N (fun I => v I * lD1 z I) * sumRows1 N (fun I => v I * lD1 z I))) +
          sumRange N (fun z => (3 : Int) * (sumRows1 N (fun I => v I * lD2 z I) * sumRows1 N (fun I => v I * lD2 z I))) =
          3 * sumRange N (fun z => if inP z then 0 else
            (v (.one z) - v (.one (f3Add n z d))) * (v (.one z) - v (.one (f3Add n z d))) +
            (v (.one z) - v (.one (f3Sub n z d))) * (v (.one z) - v (.one (f3Sub n z d)))) := by
        rw [← sumRange_add_fn, ← sumRange_mul_left]
        apply sumRange_congr; intro z hz
        by_cases hp : inP z
        · simp only [hp, ↓reduceIte, lD1, lD2]
          have h0 : sumRows1 N (fun I => v I * (0 : Int)) = 0 := by
            rw [sumRows1_congr (fun I _ => Int.mul_zero _)]; unfold sumRows1; rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
          rw [h0]; omega
        · simp only [hp, ↓reduceIte, lD1, lD2]
          rw [hsub1 z (f3Add n z d) hz (f3Add_lt n z d), hsub1 z (f3Sub n z d) hz (f3Sub_lt n z d), Int.mul_add]
      have hT5 : sumRange N (fun u => (18 : Int) * (sumRows1 N (fun I => v I * lU u I) * sumRows1 N (fun I => v I * lU u I))) =
          18 * sumRange N (fun u => if inP u then 0 else v (.one u) * v (.one u)) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro u hu
        by_cases hp : inP u
        · simp only [hp, ↓reduceIte, lU]
          have h0 : sumRows1 N (fun I => v I * (0 : Int)) = 0 := by
            rw [sumRows1_congr (fun I _ => Int.mul_zero _)]; unfold sumRows1; rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
          rw [h0]; omega
        · simp only [hp, ↓reduceIte, lU]; rw [hdot_one v u hu]
      simp only [Function.comp_def]
      rw [hs0, hpa, hpb, hpc, hsub1 a b ha hb, hsub1 a c ha (f3Third_lt n a b), hsub1 b c hb (f3Third_lt n a b),
          hT3, hT5]
      have h4a : 3 * sumRange N (fun z => if inP z then 0 else
            (v (.one z) - v (.one (f3Add n z d))) * (v (.one z) - v (.one (f3Add n z d))) +
            (v (.one z) - v (.one (f3Sub n z d))) * (v (.one z) - v (.one (f3Sub n z d)))) =
          sumRange N (fun z => 3 * (sumRows1 N (fun I => v I * lD1 z I) * sumRows1 N (fun I => v I * lD1 z I))) +
          sumRange N (fun z => 3 * (sumRows1 N (fun I => v I * lD2 z I) * sumRows1 N (fun I => v I * lD2 z I))) := hT4.symm
      rw [h4a]; dsimp only [N, c, d, inP]; simp only [Int.mul_add]
      have hsum_match : ∀ f : Row1 → Int, (∀ I, I.valid (3 ^ n) → f I = w0 I * v I) →
          sumRows1 (3 ^ n) f = sumRows1 (3 ^ n) (fun I => w0 I * v I) := fun _ h => sumRows1_congr h
      conv => lhs; rw [hsum_match _ (fun I _ => by cases I <;> rfl)]
      omega
    have hloc_symm : ∀ I J, I.valid N → J.valid N → loc1Mat (muCap n) a b c I J = loc1Mat (muCap n) a b c J I := by
      intro I J _ _
      have hu : unionRow1ToRow2 I J = unionRow1ToRow2 J I := by
        cases I with
        | empty => cases J <;> rfl
        | one i =>
          cases J with
          | empty => rfl
          | one j =>
            unfold unionRow1ToRow2
            by_cases he : i = j
            · subst he; simp
            · by_cases hlt : i < j
              · simp [he, hlt, show j ≠ i by omega, show ¬ j < i by omega]
              · simp [he, hlt, show j ≠ i by omega, show j < i by omega]
      unfold loc1Mat; rw [hu]
    have hsos_symm : ∀ I J, I.valid N → J.valid N → evalSoS1 terms I J = evalSoS1 terms J I := fun I J _ _ => by
      unfold evalSoS1; congr 1; exact List.map_congr_left (fun t _ => by ac_rfl)
    refine ⟨1, terms, by decide, ?_, fun I J hI hJ => ?_⟩
    · intro t ht; dsimp only [terms] at ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
      rcases ht with ((((h | h | h | h | h | h | h) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      all_goals try (subst h; dsimp only; decide)
      all_goals (dsimp only; decide)
    · rw [Int.one_mul]; exact eq_of_quad1_eq hloc_symm hsos_symm hquad_eq hI hJ
  refine ⟨⟨by decide, rfl, muCap_nonneg n, ?_, hM2_sos, hloc_sos⟩, muCap_sumObj n⟩
  intro S hSv hAp
  have hline : hasLineF3 n S = true := by
    cases S with
    | s0 | s1 _ | s2 _ _ => cases hAp
    | s3 a b c =>
      have ha : a < N := Nat.lt_trans hSv.1 (Nat.lt_trans hSv.2.1 hSv.2.2)
      have hb : b < N := Nat.lt_trans hSv.2.1 hSv.2.2
      have hc : c < N := hSv.2.2
      unfold hasLineF3; exact beq_iff_eq.mpr ((f3Group_isAP3_iff ha hb hc).mp hAp).2.2.2
    | s4 a b c d =>
      have ha : a < N := Nat.lt_trans hSv.1 (Nat.lt_trans hSv.2.1 (Nat.lt_trans hSv.2.2.1 hSv.2.2.2))
      have hb : b < N := Nat.lt_trans hSv.2.1 (Nat.lt_trans hSv.2.2.1 hSv.2.2.2)
      have hc : c < N := Nat.lt_trans hSv.2.2.1 hSv.2.2.2
      have hd : d < N := hSv.2.2.2
      unfold hasLineF3
      rcases hAp with h | h | h | h
      · simp [beq_iff_eq.mpr ((f3Group_isAP3_iff ha hb hc).mp h).2.2.2]
      · simp [beq_iff_eq.mpr ((f3Group_isAP3_iff ha hb hd).mp h).2.2.2]
      · simp [beq_iff_eq.mpr ((f3Group_isAP3_iff ha hc hd).mp h).2.2.2]
      · simp [beq_iff_eq.mpr ((f3Group_isAP3_iff hb hc hd).mp h).2.2.2]
  exact muCap_line_zero n S hSv hline

end Lasserre2AbelianMonoidal

