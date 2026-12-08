-- SPDX-License-Identifier: Apache-2.0

import Challenge

/-!
# Palomar Zero-Import Verified Solution (`lean/palomar_ag27_spectral_sos/Solution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Zero external imports, zero `sorry`, zero `admit`, zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG27SpectralSoS

/-! ## Part 1 Proof. Walsh–Hoffman Odd-Cycle Spectral Bound & Folded 7-Cube -/

private theorem sumInt_add {α : Type} (f g : α → Int) :
    ∀ L : List α, sumInt (fun x => f x + g x) L = sumInt f L + sumInt g L
  | [] => rfl
  | x :: xs => by simp only [sumInt, sumInt_add f g xs]; omega

private theorem sumInt_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ L : List α, sumInt (fun x => c * f x) L = c * sumInt f L
  | [] => by simp [sumInt]
  | x :: xs => by simp only [sumInt, sumInt_mul_left c f xs, Int.mul_add]

private theorem sumInt_mul_right {α : Type} (f : α → Int) (c : Int) :
    ∀ L : List α, sumInt (fun x => f x * c) L = sumInt f L * c
  | [] => by simp [sumInt]
  | x :: xs => by simp only [sumInt, sumInt_mul_right f c xs, Int.add_mul]

private theorem sumInt_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Int) :
    sumInt (fun a => sumInt (fun b => f a b) L2) L1 =
    sumInt (fun b => sumInt (fun a => f a b) L1) L2 := by
  induction L1 with
  | nil =>
    change 0 = sumInt (fun _ => (0 : Int)) L2
    induction L2 with
    | nil => rfl
    | cons _ _ ih => simp only [sumInt, ← ih]; rfl
  | cons a as ih => simp only [sumInt, ih, ← sumInt_add]

private theorem sumInt_perm_eq {α : Type} {L1 L2 : List α} (h : L1.Perm L2) (f : α → Int) :
    sumInt f L1 = sumInt f L2 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumInt, ih]
  | swap _ _ _ => simp only [sumInt]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem sumInt_congr {α : Type} {f g : α → Int} :
    ∀ {L : List α}, (∀ x ∈ L, f x = g x) → sumInt f L = sumInt g L
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sumInt, h x (List.mem_cons_self ..),
      sumInt_congr (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumInt_le {α : Type} {f g : α → Int} :
    ∀ {L : List α}, (∀ x ∈ L, f x ≤ g x) → sumInt f L ≤ sumInt g L
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hxs := sumInt_le (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumInt]; omega

private theorem sumInt_eq_zero {α : Type} {f : α → Int} :
    ∀ {L : List α}, (∀ x ∈ L, f x = 0) → sumInt f L = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sumInt, h x (List.mem_cons_self ..),
      sumInt_eq_zero (fun y hy => h y (List.mem_cons_of_mem x hy))]; rfl

private theorem sumInt_const {α : Type} (c : Int) :
    ∀ L : List α, sumInt (fun _ => c) L = (L.length : Int) * c
  | [] => by simp [sumInt]
  | _ :: xs => by
    simp only [sumInt, sumInt_const c xs, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem sumInt_ind_eq_card {m : Nat} (A : Fin m → Bool) :
    sumInt (fun x : Fin m => if A x then (1 : Int) else 0) (List.finRange m) = (cardFin A : Int) := by
  unfold cardFin
  have hgen : ∀ L : List (Fin m), sumInt (fun x => if A x then (1 : Int) else 0) L = ((L.filter (fun x => A x)).length : Int) := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [sumInt, List.filter_cons, ih]
      cases A x <;> simp <;> omega
  exact hgen (List.finRange m)

private theorem parityDot_xor_right (n x y z : Nat) :
    parityDot n x (y ^^^ z) = xor (parityDot n x y) (parityDot n x z) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [parityDot, Nat.testBit_xor, ih]
    cases x.testBit k <;> cases y.testBit k <;> cases z.testBit k <;> cases parityDot k x y <;> cases parityDot k x z <;> rfl

private theorem parityDot_zero_left (n y : Nat) : parityDot n 0 y = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [parityDot, ih]

private theorem parityDot_zero_right (n x : Nat) : parityDot n x 0 = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [parityDot, ih]

private theorem walshSign_xor_right (n x y z : Nat) :
    walshSign n x (y ^^^ z) = walshSign n x y * walshSign n x z := by
  unfold walshSign; rw [parityDot_xor_right]
  cases parityDot n x y <;> cases parityDot n x z <;> decide

private theorem walshSign_comm (n x y : Nat) : walshSign n x y = walshSign n y x := by
  have hc : ∀ k, parityDot k x y = parityDot k y x := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => simp only [parityDot, Bool.and_comm, ih]
  unfold walshSign; rw [hc n]

private theorem xor_lt_pow2 {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ^^^ b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

private theorem xor_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]

private theorem sumInt_finRange_xor (n : Nat) (d : Fin (2 ^ n)) (f : Fin (2 ^ n) → Int) :
    sumInt (fun x : Fin (2 ^ n) => f ⟨x.val ^^^ d.val, xor_lt_pow2 x.isLt d.isLt⟩) (List.finRange (2 ^ n)) =
    sumInt f (List.finRange (2 ^ n)) := by
  let g : Fin (2 ^ n) → Fin (2 ^ n) := fun x => ⟨x.val ^^^ d.val, xor_lt_pow2 x.isLt d.isLt⟩
  have hinv : ∀ x, g (g x) = x := fun x => Fin.ext (xor_cancel_right x.val d.val)
  have hperm : ((List.finRange (2 ^ n)).map g).Perm (List.finRange (2 ^ n)) := by
    have hnd_map : ((List.finRange (2 ^ n)).map g).Nodup := by
      have hinj : ∀ x y, g x = g y → x = y := fun x y h => by rw [← hinv x, ← hinv y, h]
      have hgen : ∀ L : List (Fin (2 ^ n)), L.Nodup → (L.map g).Nodup := by
        intro L hL; induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hL
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hgy⟩
          exact hx (hinj y x hgy ▸ hy)
      exact hgen _ (List.nodup_finRange _)
    exact (List.perm_ext_iff_of_nodup hnd_map (List.nodup_finRange _)).mpr (fun y => by
      simp only [List.mem_map, List.mem_finRange, iff_true]
      exact ⟨g y, trivial, hinv y⟩)
  have hmap : sumInt (fun x => f (g x)) (List.finRange (2 ^ n)) = sumInt f ((List.finRange (2 ^ n)).map g) := by
    have hgen : ∀ L : List (Fin (2 ^ n)), sumInt (fun x => f (g x)) L = sumInt f (L.map g) := by
      intro L; induction L with
      | nil => rfl
      | cons _ _ ih => simp [sumInt, ih]
    exact hgen _
  rw [hmap]
  exact sumInt_perm_eq hperm f

private theorem walsh_orthogonality (n : Nat) (x : Fin (2 ^ n)) :
    sumInt (fun χ : Fin (2 ^ n) => walshSign n χ.val x.val) (List.finRange (2 ^ n)) =
    if x.val = 0 then (2 ^ n : Int) else 0 := by
  by_cases hx : x.val = 0
  · rw [ite_eq_left hx]
    have h1 : ∀ χ ∈ List.finRange (2 ^ n), walshSign n χ.val x.val = 1 := fun χ _ => by
      rw [hx]; unfold walshSign; rw [parityDot_zero_right]; rfl
    rw [sumInt_congr h1, sumInt_const, List.length_finRange, Int.mul_one, Int.natCast_pow]; rfl
  · rw [ite_eq_right hx]
    -- Find a set bit `k < n` of `x.val` and shift `χ ↦ χ ⊕ 2^k`!
    have hexBit : ∃ k < n, x.val.testBit k = true := by
      apply Classical.byContradiction; intro hno
      apply hx; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.zero_testBit]
      by_cases hkn : k < n
      · cases hb : x.val.testBit k
        · rfl
        · exact False.elim (hno ⟨k, hkn, hb⟩)
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨k, hkn, hbk⟩ := hexBit
    have h2k_lt : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) hkn
    let e : Fin (2 ^ n) := ⟨2 ^ k, h2k_lt⟩
    have hpar_e : parityDot n (2 ^ k) x.val = true := by
      have hgen : ∀ m, (k < m → parityDot m (2 ^ k) x.val = true) ∧ (m ≤ k → parityDot m (2 ^ k) x.val = false) := by
        intro m; induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ r ih =>
          constructor
          · intro hkr
            unfold parityDot
            by_cases heq : k = r
            · subst heq
              rw [Nat.testBit_two_pow_self, hbk, ih.2 (Nat.le_refl k)]; rfl
            · have hne : k ≠ r := heq
              have htb : (2 ^ k).testBit r = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false hne
              rw [htb, Bool.false_and, ih.1 (by omega)]; rfl
          · intro hrk
            unfold parityDot
            have hne : k ≠ r := by omega
            have htb : (2 ^ k).testBit r = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false hne
            rw [htb, Bool.false_and, ih.2 (by omega)]; rfl
      exact (hgen n).1 hkn
    have hS_neg : sumInt (fun χ : Fin (2 ^ n) => walshSign n χ.val x.val) (List.finRange (2 ^ n)) =
        -(sumInt (fun χ : Fin (2 ^ n) => walshSign n χ.val x.val) (List.finRange (2 ^ n))) := by
      have hsh := (sumInt_finRange_xor n e (fun χ => walshSign n χ.val x.val)).symm
      have hpt : ∀ χ ∈ List.finRange (2 ^ n),
          walshSign n (χ.val ^^^ e.val) x.val = -(walshSign n χ.val x.val) := fun χ _ => by
        rw [walshSign_comm n (χ.val ^^^ e.val) x.val, walshSign_xor_right, walshSign_comm n x.val χ.val,
            walshSign_comm n x.val e.val]
        have he : walshSign n e.val x.val = -1 := by unfold walshSign; dsimp only [e]; rw [hpar_e]; rfl
        rw [he]; omega
      have hneg : ∀ (L : List (Fin (2 ^ n))) (g : Fin (2 ^ n) → Int), sumInt (fun a => -(g a)) L = -(sumInt g L) := by
        intro L g; induction L with
        | nil => rfl
        | cons _ _ ih => simp only [sumInt, ih]; omega
      calc sumInt (fun χ : Fin (2 ^ n) => walshSign n χ.val x.val) (List.finRange (2 ^ n))
          = sumInt (fun χ : Fin (2 ^ n) => walshSign n (χ.val ^^^ e.val) x.val) (List.finRange (2 ^ n)) := hsh
        _ = sumInt (fun χ : Fin (2 ^ n) => -(walshSign n χ.val x.val)) (List.finRange (2 ^ n)) := sumInt_congr hpt
        _ = -(sumInt (fun χ : Fin (2 ^ n) => walshSign n χ.val x.val) (List.finRange (2 ^ n))) := hneg _ _
    omega

private theorem walsh_parseval (n : Nat) (A : Fin (2 ^ n) → Bool) :
    sumInt (fun χ : Fin (2 ^ n) => walshHat n A χ * walshHat n A χ) (List.finRange (2 ^ n)) =
    (2 ^ n : Int) * (cardFin A : Int) := by
  have hexp : ∀ χ : Fin (2 ^ n), walshHat n A χ * walshHat n A χ =
      sumInt (fun x : Fin (2 ^ n) => sumInt (fun y : Fin (2 ^ n) =>
        if A x && A y then walshSign n χ.val (x.val ^^^ y.val) else 0) (List.finRange (2 ^ n))) (List.finRange (2 ^ n)) := by
    intro χ; unfold walshHat
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro y _
    cases A x <;> cases A y <;> simp [walshSign_xor_right]
  rw [sumInt_congr (fun χ _ => hexp χ), sumInt_swap]
  have hinner : ∀ x ∈ List.finRange (2 ^ n),
      sumInt (fun χ => sumInt (fun y => if A x && A y then walshSign n χ.val (x.val ^^^ y.val) else 0) (List.finRange (2 ^ n)))
        (List.finRange (2 ^ n)) =
      if A x then (2 ^ n : Int) else 0 := by
    intro x _
    rw [sumInt_swap]
    have hpt : ∀ y ∈ List.finRange (2 ^ n),
        sumInt (fun χ : Fin (2 ^ n) => if A x && A y then walshSign n χ.val (x.val ^^^ y.val) else 0) (List.finRange (2 ^ n)) =
        if y = x then (if A x then (2 ^ n : Int) else 0) else 0 := by
      intro y _
      by_cases hxy : y = x
      · subst hxy
        rw [ite_eq_left rfl]
        cases hAx : A y
        · exact sumInt_eq_zero (fun _ _ => rfl)
        · simp only [Bool.and_self, ↓reduceIte]
          have h0 : (⟨y.val ^^^ y.val, xor_lt_pow2 y.isLt y.isLt⟩ : Fin (2 ^ n)).val = 0 := Nat.xor_self y.val
          have ho := walsh_orthogonality n ⟨y.val ^^^ y.val, xor_lt_pow2 y.isLt y.isLt⟩
          rw [ite_eq_left h0] at ho; exact ho
      · rw [ite_eq_right hxy]
        cases hAxy : (A x && A y)
        · exact sumInt_eq_zero (fun _ _ => rfl)
        · simp only [↓reduceIte]
          have hne0 : (⟨x.val ^^^ y.val, xor_lt_pow2 x.isLt y.isLt⟩ : Fin (2 ^ n)).val ≠ 0 := by
            intro h0; apply hxy; apply Fin.ext
            have h1 := congrArg (· ^^^ y.val) h0
            rw [Nat.zero_xor, xor_cancel_right] at h1; exact h1.symm
          have ho := walsh_orthogonality n ⟨x.val ^^^ y.val, xor_lt_pow2 x.isLt y.isLt⟩
          rw [ite_eq_right hne0] at ho; exact ho
    rw [sumInt_congr hpt]
    have hsing : ∀ (L : List (Fin (2 ^ n))) (c : Int), L.Nodup → x ∈ L →
        sumInt (fun y => if y = x then c else 0) L = c := by
      intro L c hnd hxL; induction L with
      | nil => cases hxL
      | cons a as ih =>
        obtain ⟨hanot, hasnd⟩ := List.nodup_cons.mp hnd
        by_cases hax : a = x
        · subst hax; simp only [sumInt, ↓reduceIte]
          rw [sumInt_eq_zero (fun y hy => ite_eq_right (fun (h : y = a) => hanot (h ▸ hy))), Int.add_zero]
        · simp only [sumInt, ite_eq_right hax, Int.zero_add]
          exact ih hasnd ((List.mem_cons.mp hxL).elim (fun h => absurd h.symm hax) id)
    exact hsing (List.finRange (2 ^ n)) _ (List.nodup_finRange _) (List.mem_finRange x)
  rw [sumInt_congr hinner]
  have hm : sumInt (fun x : Fin (2 ^ n) => if A x then (2 ^ n : Int) else 0) (List.finRange (2 ^ n)) =
      (2 ^ n : Int) * sumInt (fun x : Fin (2 ^ n) => if A x then (1 : Int) else 0) (List.finRange (2 ^ n)) := by
    rw [← sumInt_mul_left]; apply sumInt_congr; intro x _; cases A x <;> simp
  rw [hm, sumInt_ind_eq_card]

private theorem walsh_avoids_zero (n : Nat) (A : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n))
    (hav : avoidsDir n A d = true) :
    sumInt (fun χ : Fin (2 ^ n) => walshSign n χ.val d.val * (walshHat n A χ * walshHat n A χ))
      (List.finRange (2 ^ n)) = 0 := by
  have hexp : ∀ χ : Fin (2 ^ n), walshSign n χ.val d.val * (walshHat n A χ * walshHat n A χ) =
      sumInt (fun x : Fin (2 ^ n) => sumInt (fun y : Fin (2 ^ n) =>
        if A x && A y then walshSign n χ.val ((x.val ^^^ y.val) ^^^ d.val) else 0) (List.finRange (2 ^ n)))
        (List.finRange (2 ^ n)) := by
    intro χ; unfold walshHat
    rw [← sumInt_mul_right, ← sumInt_mul_left]
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_left, ← sumInt_mul_left]
    apply sumInt_congr; intro y _
    cases A x <;> cases A y <;> simp [walshSign_xor_right]; ac_rfl
  rw [sumInt_congr (fun χ _ => hexp χ), sumInt_swap]
  apply sumInt_eq_zero; intro x _
  rw [sumInt_swap]
  apply sumInt_eq_zero; intro y _
  cases hAx : A x
  · exact sumInt_eq_zero (fun _ _ => rfl)
  · cases hAy : A y
    · exact sumInt_eq_zero (fun _ _ => rfl)
    · simp only [Bool.and_self, ↓reduceIte]
      have hne0 : ((x.val ^^^ y.val) ^^^ d.val) ≠ 0 := by
        intro h0
        have h1 : y.val = x.val ^^^ d.val := by
          have := congrArg (· ^^^ d.val) h0
          rw [Nat.zero_xor, xor_cancel_right] at this
          have h2 := congrArg (x.val ^^^ ·) this
          have hl : x.val ^^^ (x.val ^^^ y.val) = y.val := by
            apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]
          rw [hl] at h2; exact h2
        have hxav := List.all_eq_true.mp hav x (List.mem_finRange x)
        have hlt : x.val ^^^ d.val < 2 ^ n := xor_lt_pow2 x.isLt d.isLt
        simp only [hAx, ↓reduceIte, hlt, dite_true] at hxav
        have hy_eq : (⟨x.val ^^^ d.val, hlt⟩ : Fin (2 ^ n)) = y := Fin.ext h1.symm
        rw [hy_eq, hAy] at hxav; cases hxav
      have ho := walsh_orthogonality n ⟨(x.val ^^^ y.val) ^^^ d.val, xor_lt_pow2 (xor_lt_pow2 x.isLt y.isLt) d.isLt⟩
      rw [ite_eq_right hne0] at ho; exact ho

private theorem walsh_sum_ge_neg (n : Nat) (χ : Fin (2 ^ n)) (L : List (Fin (2 ^ n)))
    (hodd : L.length % 2 = 1) (hxor : xorList L = 0) :
    (2 : Int) - (L.length : Int) ≤ sumInt (fun d => walshSign n χ.val d.val) L := by
  have hprod : ∀ (M : List (Fin (2 ^ n))) (init : Nat),
      (M.foldl (fun acc d => acc ^^^ d.val) init) = init ^^^ xorList M := by
    intro M; induction M with
    | nil => intro init; unfold xorList; simp
    | cons d ds ih =>
      intro init; unfold xorList
      simp only [List.foldl_cons, Nat.zero_xor, ih]
      apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]
  have hparity_prod : ∀ M : List (Fin (2 ^ n)),
      parityDot n χ.val (xorList M) =
      decide (((M.filter (fun d => parityDot n χ.val d.val)).length % 2) = 1) := by
    intro M; induction M with
    | nil => unfold xorList; simp [parityDot_zero_right]
    | cons d ds ih =>
      have hstep : xorList (d :: ds) = d.val ^^^ xorList ds := by
        unfold xorList; simp only [List.foldl_cons, Nat.zero_xor]; exact hprod ds d.val
      rw [hstep, parityDot_xor_right, ih]
      simp only [List.filter_cons]
      cases parityDot n χ.val d.val
      · simp
      · simp only [↓reduceIte, List.length_cons]
        by_cases h1 : (ds.filter (fun d => parityDot n χ.val d.val)).length % 2 = 1
        · have h0 : ((ds.filter (fun d => parityDot n χ.val d.val)).length + 1) % 2 = 0 := by omega
          simp [h1, h0]
        · have h2 : ((ds.filter (fun d => parityDot n χ.val d.val)).length + 1) % 2 = 1 := by omega
          simp [h1, h2]
  have heven : (L.filter (fun d => parityDot n χ.val d.val)).length % 2 = 0 := by
    have hp := hparity_prod L
    rw [hxor, parityDot_zero_right] at hp
    have : ¬ ((L.filter (fun d => parityDot n χ.val d.val)).length % 2 = 1) := by
      intro h1; rw [decide_eq_true h1] at hp; cases hp
    omega
  have hneg_le : (L.filter (fun d => parityDot n χ.val d.val)).length ≤ L.length - 1 := by
    have hle := List.length_filter_le (fun d => parityDot n χ.val d.val) L; omega
  have hsum_eq : ∀ M : List (Fin (2 ^ n)),
      sumInt (fun d => walshSign n χ.val d.val) M =
      (M.length : Int) - 2 * ((M.filter (fun d => parityDot n χ.val d.val)).length : Int) := by
    intro M; induction M with
    | nil => simp [sumInt]
    | cons d ds ih =>
      simp only [sumInt, List.length_cons, List.filter_cons]
      have hws : walshSign n χ.val d.val = if parityDot n χ.val d.val then -1 else 1 := rfl
      rw [hws, ih]
      cases parityDot n χ.val d.val <;> simp <;> omega
  rw [hsum_eq L]; omega

theorem solve_Target_Walsh_Hoffman_Folded_Cube : Target_Walsh_Hoffman_Folded_Cube := by
  have hWH : ∀ (n r : Nat), 1 ≤ r → ∀ (A : Fin (2 ^ n) → Bool) (L : List (Fin (2 ^ n))),
      L.length = 2 * r + 1 → (∀ d ∈ L, avoidsDir n A d = true) → xorList L = 0 →
      4 * r * cardFin A ≤ (2 * r - 1) * 2 ^ n := by
    intro n r hr A L hlen hav hxor
    by_cases h0 : cardFin A = 0
    · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · have hsum0 : sumInt (fun χ : Fin (2 ^ n) =>
          sumInt (fun d => walshSign n χ.val d.val) L * (walshHat n A χ * walshHat n A χ))
          (List.finRange (2 ^ n)) = 0 := by
        have hrew : sumInt (fun χ : Fin (2 ^ n) =>
            sumInt (fun d => walshSign n χ.val d.val) L * (walshHat n A χ * walshHat n A χ))
            (List.finRange (2 ^ n)) =
            sumInt (fun d => sumInt (fun χ : Fin (2 ^ n) =>
              walshSign n χ.val d.val * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n))) L := by
          rw [← sumInt_swap]
          apply sumInt_congr; intro χ _; rw [← sumInt_mul_right]
        rw [hrew]; exact sumInt_eq_zero (fun d hd => walsh_avoids_zero n A d (hav d hd))
      have h0lt : 0 < 2 ^ n := Nat.two_pow_pos n
      let z0 : Fin (2 ^ n) := ⟨0, h0lt⟩
      have hhat0 : walshHat n A z0 = (cardFin A : Int) := by
        unfold walshHat; rw [← sumInt_ind_eq_card A]
        apply sumInt_congr; intro x _
        cases A x
        · rfl
        · simp only [↓reduceIte]; unfold walshSign; dsimp only [z0]; rw [parityDot_zero_left]; rfl
      have hS0 : sumInt (fun d => walshSign n z0.val d.val) L = (2 * (r : Int) + 1) := by
        have h1 : ∀ d ∈ L, walshSign n z0.val d.val = 1 := fun d _ => by
          unfold walshSign; dsimp only [z0]; rw [parityDot_zero_left]; rfl
        rw [sumInt_congr h1, sumInt_const, hlen, Int.mul_one]; omega
      have hlb : (4 * (r : Int)) * (walshHat n A z0 * walshHat n A z0) +
          (1 - 2 * (r : Int)) * sumInt (fun χ : Fin (2 ^ n) => walshHat n A χ * walshHat n A χ) (List.finRange (2 ^ n)) ≤
          sumInt (fun χ : Fin (2 ^ n) =>
            sumInt (fun d => walshSign n χ.val d.val) L * (walshHat n A χ * walshHat n A χ)) (List.finRange (2 ^ n)) := by
        have hsing : (4 * (r : Int)) * (walshHat n A z0 * walshHat n A z0) =
            sumInt (fun χ : Fin (2 ^ n) => if χ = z0 then (4 * (r : Int)) * (walshHat n A χ * walshHat n A χ) else 0)
              (List.finRange (2 ^ n)) := by
          have hgen : ∀ (M : List (Fin (2 ^ n))) (f : Fin (2 ^ n) → Int), M.Nodup → z0 ∈ M →
              sumInt (fun χ => if χ = z0 then f χ else 0) M = f z0 := by
            intro M f hnd hz; induction M with
            | nil => cases hz
            | cons a as ih =>
              obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
              by_cases h1 : a = z0
              · subst h1; simp only [sumInt, ↓reduceIte]
                rw [sumInt_eq_zero (fun y hy => ite_eq_right (fun (h : y = z0) => ha (h ▸ hy))), Int.add_zero]
              · simp only [sumInt, ite_eq_right h1, Int.zero_add]
                exact ih has ((List.mem_cons.mp hz).elim (fun h => absurd h.symm h1) id)
          exact (hgen _ (fun χ => (4 * (r : Int)) * (walshHat n A χ * walshHat n A χ))
            (List.nodup_finRange _) (List.mem_finRange z0)).symm
        rw [hsing, ← sumInt_mul_left, ← sumInt_add]
        apply sumInt_le; intro χ _
        have hsq : 0 ≤ walshHat n A χ * walshHat n A χ := by
          cases Int.le_total 0 (walshHat n A χ) with
          | inl h => exact Int.mul_nonneg h h
          | inr h => have h' : (-walshHat n A χ) * (-walshHat n A χ) = walshHat n A χ * walshHat n A χ := Int.neg_mul_neg _ _
                     rw [← h']; exact Int.mul_nonneg (by omega) (by omega)
        by_cases hχ0 : χ = z0
        · subst hχ0; rw [ite_eq_left rfl, hS0]
          have : 4 * (r : Int) * (walshHat n A z0 * walshHat n A z0) + (1 - 2 * (r : Int)) * (walshHat n A z0 * walshHat n A z0) =
              (2 * (r : Int) + 1) * (walshHat n A z0 * walshHat n A z0) := by grind
          omega
        · rw [ite_eq_right hχ0, Int.zero_add]
          have hge := walsh_sum_ge_neg n χ L (by omega) hxor
          rw [hlen] at hge
          exact Int.mul_le_mul_of_nonneg_right (by omega) hsq
      rw [hsum0, hhat0, walsh_parseval] at hlb
      have hI : (4 * (r : Int) * (cardFin A : Int)) * (cardFin A : Int) ≤
          ((2 * (r : Int) - 1) * (2 ^ n : Int)) * (cardFin A : Int) := by
        have e1 : 4 * (r : Int) * ((cardFin A : Int) * (cardFin A : Int)) = (4 * (r : Int) * (cardFin A : Int)) * (cardFin A : Int) := by ac_rfl
        have e2 : (1 - 2 * (r : Int)) * ((2 ^ n : Int) * (cardFin A : Int)) = -(((2 * (r : Int) - 1) * (2 ^ n : Int)) * (cardFin A : Int)) := by grind
        omega
      have hI2 := Int.le_of_mul_le_mul_right hI (by omega : (0 : Int) < (cardFin A : Int))
      have hN : (((4 * r * cardFin A : Nat) : Int)) ≤ (((2 * r - 1) * 2 ^ n : Nat) : Int) := by
        have hc1 : (((4 * r * cardFin A : Nat) : Int)) = 4 * (r : Int) * (cardFin A : Int) := by
          simp only [Int.natCast_mul]; rfl
        have hc2 : ((((2 * r - 1) * 2 ^ n : Nat) : Int)) = (2 * (r : Int) - 1) * (2 ^ n : Int) := by
          rw [Int.natCast_mul, Int.natCast_pow, Int.ofNat_sub (by omega : 1 ≤ 2 * r), Int.natCast_mul]; rfl
        omega
      exact Int.ofNat_le.mp hN
  have hw_ok : (foldedCube7Gens.all (fun d => avoidsDir 6 foldedCube7Witness22 d)) = true ∧
      cardFin foldedCube7Witness22 = 22 := ⟨by decide, by decide⟩
  refine ⟨hWH, ⟨fun d hd => List.all_eq_true.mp hw_ok.1 d hd, hw_ok.2⟩, ?_, by decide⟩
  intro A hAv
  have h63 := hWH 6 3 (by decide) A foldedCube7Gens (by decide) hAv (by decide)
  omega

/-! ## Part 2 Proof. Exact 428-Element Affine-Fiber Witness in `(ℤ/4ℤ)^5` & Projective Ceiling -/

private theorem witness428_cross_ok :
    (List.finRange 32).all (fun c1 => (List.finRange 32).all (fun c2 =>
      let cg := c1.val ^^^ c2.val
      let s1 := fiberSpec428 c1
      let s2 := fiberSpec428 c2
      (c1 == c2) ||
      parityDot 5 s1.1 cg || parityDot 5 s1.2.1 cg || parityDot 5 s1.2.2.1 cg ||
      parityDot 5 s2.1 cg || parityDot 5 s2.2.1 cg || parityDot 5 s2.2.2.1 cg)) = true := by
  decide

private def fiberCard428 (c : Fin 32) : Nat :=
  ((List.finRange 32).filter (fun v =>
    let (p1, p2, p3, b1) := fiberSpec428 c
    (parityDot 5 p1 v.val == b1) && !(parityDot 5 p2 v.val) && !(parityDot 5 p3 v.val))).length

private theorem sum_fiberCard428_eq :
    sumInt (fun c : Fin 32 => (fiberCard428 c : Int)) (List.finRange 32) = 428 := by decide

private theorem witness428_card_ok : cardFin witness428 = 428 := by
  have hgrid : ((List.finRange 32).flatMap (fun c : Fin 32 =>
      (List.finRange 32).map (fun v : Fin 32 => (⟨c.val * 32 + v.val, by omega⟩ : Fin 1024)))).Perm
      (List.finRange 1024) := by
    have hnd : ((List.finRange 32).flatMap (fun c : Fin 32 =>
        (List.finRange 32).map (fun v : Fin 32 => (⟨c.val * 32 + v.val, by omega⟩ : Fin 1024)))).Nodup := by
      have hgen : ∀ L : List (Fin 32), L.Nodup →
          (L.flatMap (fun c : Fin 32 => (List.finRange 32).map (fun v : Fin 32 => (⟨c.val * 32 + v.val, by omega⟩ : Fin 1024)))).Nodup := by
        intro L hL; induction L with
        | nil => exact List.nodup_nil
        | cons c cs ih =>
          obtain ⟨hcnot, hcs⟩ := List.nodup_cons.mp hL
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ih hcs, ?_⟩
          · have hmap_nd : ∀ M : List (Fin 32), M.Nodup →
                (M.map (fun v : Fin 32 => (⟨c.val * 32 + v.val, by omega⟩ : Fin 1024))).Nodup := by
              intro M hM; induction M with
              | nil => exact List.nodup_nil
              | cons v vs ihv =>
                obtain ⟨hvnot, hvs⟩ := List.nodup_cons.mp hM
                refine List.nodup_cons.mpr ⟨fun hm => ?_, ihv hvs⟩
                rcases List.mem_map.mp hm with ⟨v', hv', heq⟩
                have hv_eq : v' = v := Fin.ext (by have h' := congrArg Fin.val heq; dsimp only at h'; omega)
                exact hvnot (hv_eq ▸ hv')
            exact hmap_nd _ (List.nodup_finRange _)
          · intro x hx y hy hxy; subst hxy
            rcases List.mem_map.mp hx with ⟨v1, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨c2, hc2, h2⟩
            rcases List.mem_map.mp h2 with ⟨v2, _, heq⟩
            have hc_eq : c2 = c := Fin.ext (by have h' := congrArg Fin.val heq; dsimp only at h'; omega)
            exact hcnot (hc_eq ▸ hc2)
      exact hgen _ (List.nodup_finRange _)
    exact (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr (fun x => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨⟨x.val / 32, by omega⟩, ⟨x.val % 32, by omega⟩, Fin.ext (by dsimp; omega)⟩)
  have h1 : (cardFin witness428 : Int) =
      sumInt (fun x : Fin 1024 => if witness428 x then (1 : Int) else 0) (List.finRange 1024) :=
    (sumInt_ind_eq_card witness428).symm
  have h2 := (sumInt_perm_eq hgrid (fun x : Fin 1024 => if witness428 x then (1 : Int) else 0)).symm
  have hflat : ∀ (L : List (Fin 32)) (g : Fin 32 → List (Fin 1024)) (f : Fin 1024 → Int),
      sumInt f (L.flatMap g) = sumInt (fun c => sumInt f (g c)) L := by
    intro L g f; induction L with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons, sumInt, ← ih]
      have happ : ∀ (A B : List (Fin 1024)), sumInt f (A ++ B) = sumInt f A + sumInt f B := by
        intro A B; induction A with
        | nil => simp [sumInt]
        | cons _ _ ihA => simp only [List.cons_append, sumInt, ihA]; omega
      exact happ _ _
  have hmap : ∀ (L : List (Fin 32)) (g : Fin 32 → Fin 1024) (f : Fin 1024 → Int),
      sumInt f (L.map g) = sumInt (fun v => f (g v)) L := by
    intro L g f; induction L with
    | nil => rfl
    | cons _ _ ih => simp [sumInt, ih]
  rw [hflat] at h2
  have hrow : ∀ c ∈ List.finRange 32,
      sumInt (fun x : Fin 1024 => if witness428 x then (1 : Int) else 0)
        ((List.finRange 32).map (fun v : Fin 32 => (⟨c.val * 32 + v.val, by omega⟩ : Fin 1024))) =
      (fiberCard428 c : Int) := by
    intro c _
    rw [hmap]
    have hpt : ∀ v ∈ List.finRange 32,
        (if witness428 ⟨c.val * 32 + v.val, by omega⟩ then (1 : Int) else 0) =
        (if (let (p1, p2, p3, b1) := fiberSpec428 c
             (parityDot 5 p1 v.val == b1) && !(parityDot 5 p2 v.val) && !(parityDot 5 p3 v.val)) then (1 : Int) else 0) := by
      intro v _
      unfold witness428
      have hdiv : (⟨(c.val * 32 + v.val) / 32, by omega⟩ : Fin 32) = c := Fin.ext (by dsimp only; omega)
      have hmod : (c.val * 32 + v.val) % 32 = v.val := by omega
      rw [hdiv, hmod]
    rw [sumInt_congr hpt]
    unfold fiberCard428
    have hgen : ∀ (L : List (Fin 32)) (p : Fin 32 → Bool),
        sumInt (fun v => if p v then (1 : Int) else 0) L = ((L.filter p).length : Int) := by
      intro L p; induction L with
      | nil => rfl
      | cons v vs ih => simp only [sumInt, List.filter_cons, ih]; cases p v <;> simp <;> omega
    exact hgen _ _
  rw [sumInt_congr hrow, sum_fiberCard428_eq] at h2
  omega

private theorem z4Pow5Add_parts (a b : Nat) (ha : a < 1024) (hb : b < 1024) :
    z4Pow5Add a b < 1024 ∧
    z4Pow5Add a b / 32 = (a / 32) ^^^ (b / 32) ∧
    z4Pow5Add a b % 32 = ((a % 32) ^^^ (b % 32)) ^^^ ((a / 32) &&& (b / 32)) := by
  have hc : (a / 32) ^^^ (b / 32) < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
  have hand : (a / 32) &&& (b / 32) < 32 := Nat.and_lt_two_pow _ (by omega : b / 32 < 2 ^ 5)
  have hv : ((a % 32) ^^^ (b % 32)) ^^^ ((a / 32) &&& (b / 32)) < 32 :=
    Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)) hand
  unfold z4Pow5Add; dsimp only; refine ⟨by omega, by omega, by omega⟩

private theorem affine_no_xor (s : Nat × Nat × Nat × Bool) (v cg : Nat)
    (h1 : ((parityDot 5 s.1 v == s.2.2.2) && !(parityDot 5 s.2.1 v) && !(parityDot 5 s.2.2.1 v)) = true)
    (h2 : ((parityDot 5 s.1 (v ^^^ cg) == s.2.2.2) && !(parityDot 5 s.2.1 (v ^^^ cg)) && !(parityDot 5 s.2.2.1 (v ^^^ cg))) = true)
    (hp : parityDot 5 s.1 cg = true ∨ parityDot 5 s.2.1 cg = true ∨ parityDot 5 s.2.2.1 cg = true) :
    False := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', parityDot_xor_right] at h1 h2
  rcases hp with h | h | h
  · rw [h, h1.1.1] at h2; cases s.2.2.2 <;> simp at h2
  · rw [h, h1.1.2] at h2; cases h2.1.2
  · rw [h, h1.2] at h2; cases h2.2

theorem solve_Target_Z4Pow5_428_Witness_And_Projective : Target_Z4Pow5_428_Witness_And_Projective := by
  refine ⟨⟨?_, witness428_card_ok⟩, fun h hh => ⟨by omega, by omega⟩, by decide⟩
  intro a g; dsimp only
  intro hg h1 h2 h3 ha02 ⟨m0, m1, m2, m3⟩
  have hp1 := z4Pow5Add_parts a.val g.val a.isLt g.isLt
  have hp2 := z4Pow5Add_parts (z4Pow5Add a.val g.val) g.val h1 g.isLt
  have hp3 := z4Pow5Add_parts (z4Pow5Add (z4Pow5Add a.val g.val) g.val) g.val h2 g.isLt
  have hc2_eq : z4Pow5Add (z4Pow5Add a.val g.val) g.val / 32 = a.val / 32 := by
    rw [hp2.2.1, hp1.2.1, xor_cancel_right]
  have hv2_eq : z4Pow5Add (z4Pow5Add a.val g.val) g.val % 32 = (a.val % 32) ^^^ (g.val / 32) := by
    rw [hp2.2.2, hp1.2.1, hp1.2.2]
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor, Nat.testBit_and]
    cases (a.val % 32).testBit i <;> cases (g.val % 32).testBit i <;>
      cases (a.val / 32).testBit i <;> cases (g.val / 32).testBit i <;> rfl
  have hc3_eq : z4Pow5Add (z4Pow5Add (z4Pow5Add a.val g.val) g.val) g.val / 32 = (a.val / 32) ^^^ (g.val / 32) := by
    rw [hp3.2.1, hc2_eq]
  have hv3_eq : z4Pow5Add (z4Pow5Add (z4Pow5Add a.val g.val) g.val) g.val % 32 =
      (z4Pow5Add a.val g.val % 32) ^^^ (g.val / 32) := by
    rw [hp3.2.2, hc2_eq, hv2_eq, hp1.2.2]
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor, Nat.testBit_and]
    cases (a.val % 32).testBit i <;> cases (g.val % 32).testBit i <;>
      cases (a.val / 32).testBit i <;> cases (g.val / 32).testBit i <;> rfl
  by_cases hcg : g.val / 32 = 0
  · apply ha02
    have hq : z4Pow5Add (z4Pow5Add a.val g.val) g.val / 32 = a.val / 32 := hc2_eq
    have hr : z4Pow5Add (z4Pow5Add a.val g.val) g.val % 32 = a.val % 32 := by rw [hv2_eq, hcg, Nat.xor_zero]
    omega
  · let c1 : Fin 32 := ⟨a.val / 32, by omega⟩
    let c2 : Fin 32 := ⟨(a.val / 32) ^^^ (g.val / 32), Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)⟩
    have hc12 : (c1 == c2) = false := by
      apply beq_false_of_ne; intro h; apply hcg
      have hv : c1.val = c2.val := congrArg Fin.val h
      have h' := congrArg (c1.val ^^^ ·) hv
      have hl : c1.val ^^^ c1.val = 0 := Nat.xor_self _
      have hr : c1.val ^^^ (c1.val ^^^ (g.val / 32)) = g.val / 32 := by
        apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]
      dsimp only [c1, c2] at h' hl hr; omega
    have hxor12 : c1.val ^^^ c2.val = g.val / 32 := by
      dsimp only [c1, c2]; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]
    have hcr := List.all_eq_true.mp (List.all_eq_true.mp witness428_cross_ok c1 (List.mem_finRange c1)) c2 (List.mem_finRange c2)
    simp only [hc12, Bool.false_or, hxor12, Bool.or_eq_true] at hcr
    have hsplit : (parityDot 5 (fiberSpec428 c1).1 (g.val / 32) = true ∨
                   parityDot 5 (fiberSpec428 c1).2.1 (g.val / 32) = true ∨
                   parityDot 5 (fiberSpec428 c1).2.2.1 (g.val / 32) = true) ∨
                  (parityDot 5 (fiberSpec428 c2).1 (g.val / 32) = true ∨
                   parityDot 5 (fiberSpec428 c2).2.1 (g.val / 32) = true ∨
                   parityDot 5 (fiberSpec428 c2).2.2.1 (g.val / 32) = true) := by
      grind
    rcases hsplit with hA | hB
    · unfold witness428 at m0 m2
      have hfc2 : (⟨z4Pow5Add (z4Pow5Add a.val g.val) g.val / 32, by omega⟩ : Fin 32) = c1 := Fin.ext hc2_eq
      rw [hfc2, hv2_eq] at m2
      exact affine_no_xor (fiberSpec428 c1) (a.val % 32) (g.val / 32) m0 m2 hA
    · unfold witness428 at m1 m3
      have hfc1 : (⟨z4Pow5Add a.val g.val / 32, by omega⟩ : Fin 32) = c2 := Fin.ext hp1.2.1
      have hfc3 : (⟨z4Pow5Add (z4Pow5Add (z4Pow5Add a.val g.val) g.val) g.val / 32, by omega⟩ : Fin 32) = c2 := Fin.ext hc3_eq
      rw [hfc1] at m1; rw [hfc3, hv3_eq] at m3
      exact affine_no_xor (fiberSpec428 c2) (z4Pow5Add a.val g.val % 32) (g.val / 32) m1 m3 hB

/-! ## Part 3 Proof. Constructive Ceiling `k`-th Root & Complete `k = 3` Twin Completion -/

private theorem ceilKthRootAux_ge (k N : Nat) : ∀ (f cur : Nat), cur ≤ ceilKthRootAux k N f cur
  | 0, cur => Nat.le_refl cur
  | f + 1, cur => by
    unfold ceilKthRootAux
    by_cases h : N ≤ cur ^ k
    · rw [ite_eq_left h]; exact Nat.le_refl cur
    · rw [ite_eq_right h]; exact Nat.le_trans (Nat.le_succ cur) (ceilKthRootAux_ge k N f (cur + 1))

private theorem ceilKthRootAux_spec (k N : Nat) (hk : 1 ≤ k) :
    ∀ (f cur : Nat), N ≤ (cur + f) ^ k → (1 ≤ cur → (cur - 1) ^ k < N ∨ N = 0) →
      N ≤ (ceilKthRootAux k N f cur) ^ k ∧ (1 ≤ N → (ceilKthRootAux k N f cur - 1) ^ k < N)
  | 0, cur, hle, hlt => ⟨by simpa [ceilKthRootAux] using hle, fun hN => by
      have h1 : 1 ≤ cur := by
        cases cur with
        | zero => simp [Nat.zero_pow (by omega : 0 < k)] at hle; omega
        | succ _ => omega
      rcases hlt h1 with h | h
      · simpa [ceilKthRootAux] using h
      · omega⟩
  | f + 1, cur, hle, hlt => by
    unfold ceilKthRootAux
    by_cases h : N ≤ cur ^ k
    · rw [ite_eq_left h]; refine ⟨h, fun hN => ?_⟩
      have h1 : 1 ≤ cur := by
        cases cur with
        | zero => simp [Nat.zero_pow (by omega : 0 < k)] at h; omega
        | succ _ => omega
      rcases hlt h1 with h' | h' <;> omega
    · rw [ite_eq_right h]
      apply ceilKthRootAux_spec k N hk f (cur + 1)
      · rw [show cur + 1 + f = cur + (f + 1) by omega]; exact hle
      · intro _; left; simp only [Nat.add_sub_cancel]; omega

theorem solve_Target_SuperCritical_CeilRoot_And_Twin3 : Target_SuperCritical_CeilRoot_And_Twin3 := by
  refine ⟨fun k N hk => ?_, fun u v j0 j1 huv hj01 hU hV => ?_, fun u v => ?_⟩
  · have hge := ceilKthRootAux_ge k N N 1
    have hpow : N ≤ (1 + N) ^ k :=
      Nat.le_trans (by omega : N ≤ 1 + N)
        (Nat.le_trans (by simp : 1 + N ≤ (1 + N) ^ 1) (Nat.pow_le_pow_right (by omega) hk))
    have hsp := ceilKthRootAux_spec k N hk N 1 hpow (fun _ => by
      by_cases hN : N = 0
      · exact Or.inr hN
      · left; simp [Nat.zero_pow (by omega : 0 < k)]; omega)
    exact ⟨hge, hsp.1, hsp.2⟩
  · unfold kapTwin3; rw [ite_eq_left huv]
    simp only [List.mem_append]
    rcases hU with ⟨hu0, _, _, eqU⟩ | ⟨h0u, hu1, _, _, eqU⟩ | ⟨h1u, _, _, eqU⟩ <;>
    rcases hV with ⟨hv0, _, _, eqV⟩ | ⟨h0v, hv1, _, _, eqV⟩ | ⟨h1v, _, _, eqV⟩
    · omega
    · left; left
      have hc : (u + 2 * v) % 3 = 0 ∧ u < 4 * v := ⟨by omega, by omega⟩
      rw [ite_eq_left hc, List.mem_singleton]; congr 1; omega; congr 1; omega
    · left; right
      have hc : (2 * u + v) % 3 = 0 := by omega
      rw [ite_eq_left hc, List.mem_singleton]; congr 1; omega; congr 1; omega
    · omega
    · omega
    · right
      have hc : (4 * u - v) % 3 = 0 ∧ v ≤ 4 * u := ⟨by omega, by omega⟩
      rw [ite_eq_left hc, List.mem_singleton]; congr 1; omega; congr 1; omega
    · omega
    · omega
    · omega
  · unfold kapTwin3; split
    · repeat (first | rw [List.length_append] | split | simp | omega)
    · simp

/-! ## Part 4 Proof. Localizing Zero-Row Identity & 3-Regime Super-Critical Exponent Clearance -/

private theorem sumInt_erase_eq {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {w : α}
    (hw : w ∈ L) (f : α → Int) :
    sumInt f (L.erase w) = sumInt f L - f w := by
  induction L with
  | nil => cases hw
  | cons a as ih =>
    obtain ⟨hanot, hasnd⟩ := List.nodup_cons.mp hnd
    by_cases hwa : a = w
    · subst hwa; simp only [sumInt, List.erase_cons_head]; omega
    · have hbe : (a == w) = false := beq_false_of_ne hwa
      have hwas : w ∈ as := (List.mem_cons.mp hw).elim (fun h => absurd h.symm hwa) id
      simp only [List.erase_cons, hbe, Bool.false_eq_true, ↓reduceIte, sumInt, ih hasnd hwas]; omega

theorem solve_Target_Localizing_ZeroRow_And_Phase_Regimes : Target_Localizing_ZeroRow_And_Phase_Regimes := by
  refine ⟨fun k e U w μ hk heNd heLen hwe heCover hinsU hmuW => ?_,
          fun k a b c E hk hca hcb ha hb hEq => ⟨by omega, fun _ => by omega, fun h => by rcases h with h1 | ⟨h1, h2⟩ <;> omega, fun ⟨h1, h2⟩ => by omega⟩⟩
  have h1 := sumInt_erase_eq heNd hwe (fun u => μ (insertSorted u U))
  rw [hmuW, Int.sub_zero] at h1
  have hcongr : sumInt (fun u => μ (insertSorted u U)) (e.erase w) = sumInt (fun _ => μ U) (e.erase w) := by
    apply sumInt_congr; intro u hu
    have hne : u ≠ w := fun h => List.Nodup.not_mem_erase heNd (h ▸ hu)
    have hue : u ∈ e := List.mem_of_mem_erase hu
    have huU : u ∈ U := (heCover u hue).elim (fun h => absurd h hne) id
    rw [hinsU u hue huU]
  rw [← h1, hcongr, sumInt_const, List.length_erase_of_mem hwe, heLen]
  have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hk1]; omega

/-! ## Standard-Axiom Audit -/

#print axioms solve_Target_Walsh_Hoffman_Folded_Cube
#print axioms solve_Target_Z4Pow5_428_Witness_And_Projective
#print axioms solve_Target_SuperCritical_CeilRoot_And_Twin3
#print axioms solve_Target_Localizing_ZeroRow_And_Phase_Regimes

end PalomarAG27SpectralSoS
