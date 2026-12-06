/-
  CyclicSA3H4Transition.lean — Link 3B of the Degree-6 SoS & Duality Chain (v0.21.0)

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.

  Proves the EXACT NON-SYMMETRIC Round-3 Sherali-Adams Integrality-to-Rook Phase Transition
  on the cyclic 4-AP hypergraph `H_4(Z/pZ)`:
    - `p = 7`:  `SA_3(H_4(Z_7))  = 4`          (INTEGRALLY EXACT via `{0, 1, 2, 4}`, zero integrality gap)
    - `p = 11`: `SA_3(H_4(Z_11)) = 6`          (INTEGRALLY EXACT via `{0, 1, 2, 4, 5, 7}`, zero integrality gap)
    - `p = 13`: `SA_3(H_4(Z_13)) / 13 = 39/73` (EXACT collapse to universal `Rook(4, 3)` barrier, strict gap above `6/13`)
    - `p = 17`: `SA_3(H_4(Z_17)) / 17 = 39/73` (EXACT universal `Rook(4, 3)` barrier, strict gap above `8/17`)

  NO symmetry is assumed on `y`; `AGL(1, F_p)` invariance is proved by exact group averaging.
-/

import RookFolnerSA
import RookFolnerSAExt

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace CyclicSA3H4Transition

open RookFolnerSA
open RookFolnerSAExt

/-- Decidable check for a non-trivial cyclic 4-AP `(a, a+d, a+2d, a+3d) mod p` inside `S`. -/
def hasCyclic4AP (p : Nat) (S : List Nat) : Bool :=
  (List.range p).any (fun a =>
    (List.range (p - 1)).any (fun d0 =>
      let d := d0 + 1
      S.contains a && S.contains ((a + d) % p) && S.contains ((a + 2 * d) % p) && S.contains ((a + 3 * d) % p)))

/-- Exact non-symmetric Round-3 Sherali-Adams feasibility on the cyclic 4-AP hypergraph `H_4(Z/pZ)`. -/
structure CyclicSA3H4Feasible (p D : Nat) (y : List Nat → Int) : Prop where
  posD : 0 < D
  norm_eq : ∀ S : List Nat, y (sortDedup S) = y S
  empty_eq : y [] = (D : Int)
  zero_4ap : ∀ S : List Nat, (∀ x ∈ S, x < p) → hasCyclic4AP p S = true → y S = 0
  nonneg_set : ∀ S : List Nat, (∀ x ∈ S, x < p) → S.length ≤ 4 → 0 ≤ y S
  lifted_4ap : ∀ (a b : Nat) (I J : List Nat),
    1 ≤ a → a < p → b < p →
    (∀ x ∈ I, x < p) → (∀ x ∈ J, x < p) →
    I.length + J.length ≤ 3 →
    0 ≤ (cycSubsets J).foldl (fun acc T =>
      let sgn : Int := if T.length % 2 == 1 then -1 else 1
      let base := sortDedup (I ++ T)
      let term := 3 * y base
        - y (sortDedup (b :: base))
        - y (sortDedup (((a + b) % p) :: base))
        - y (sortDedup (((2 * a + b) % p) :: base))
        - y (sortDedup (((3 * a + b) % p) :: base))
      acc + sgn * term) 0

/-! ### Core List, Modular, and Sum Helpers -/

private theorem mem_insertSorted_h4 (u x : Nat) (L : List Nat) :
    u ∈ insertSorted x L ↔ u = x ∨ u ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons h t ih =>
    unfold insertSorted
    by_cases hlt : x < h
    · simp [hlt]
    · by_cases heq : x = h
      · subst heq; simp [hlt]
      · simp [hlt, heq, ih]
        constructor
        · rintro (rfl | rfl | hu); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hu)
        · rintro (rfl | rfl | hu); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hu)

private theorem mem_sortDedup_h4 (u : Nat) (L : List Nat) : u ∈ sortDedup L ↔ u ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons h t ih => unfold sortDedup; rw [mem_insertSorted_h4, ih]; simp

private theorem length_insertSorted_le_h4 (x : Nat) (L : List Nat) :
    (insertSorted x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertSorted]
  | cons h t ih =>
    unfold insertSorted
    by_cases hlt : x < h
    · simp [hlt]
    · by_cases heq : x = h
      · subst heq; simp [hlt]
      · simp [hlt, heq]; omega

private theorem length_sortDedup_le_h4 (L : List Nat) : (sortDedup L).length ≤ L.length := by
  induction L with
  | nil => simp [sortDedup]
  | cons h t ih =>
    dsimp only [sortDedup]
    have := length_insertSorted_le_h4 h (sortDedup t)
    simp only [List.length_cons]; omega

private def isSS4 : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ isSS4 (b :: t)

private theorem isSS4_hd_lt {a : Nat} {M : List Nat} (h : isSS4 (a :: M)) {u : Nat} (hu : u ∈ M) : a < u := by
  induction M generalizing a with
  | nil => cases hu
  | cons x xs ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 hu')

private theorem isSS4_insertSorted (x : Nat) {M : List Nat} (h : isSS4 M) : isSS4 (insertSorted x M) := by
  induction M with
  | nil => trivial
  | cons a t ih =>
    unfold insertSorted
    by_cases hlt : x < a
    · simp [hlt]; exact ⟨hlt, h⟩
    · by_cases heq : x = a
      · subst heq; simp [hlt]; exact h
      · simp [hlt, heq]
        cases t with
        | nil => simp [insertSorted]; exact ⟨by omega, trivial⟩
        | cons b t2 =>
          have ih' := ih h.2
          unfold insertSorted at ih' ⊢
          by_cases hlt2 : x < b
          · simp [hlt2] at ih' ⊢; exact ⟨by omega, hlt2, h.2⟩
          · by_cases heq2 : x = b
            · subst heq2; simp [hlt2] at ih' ⊢; exact h
            · simp [hlt2, heq2] at ih' ⊢; exact ⟨h.1, ih'⟩

private theorem isSS4_sortDedup (L : List Nat) : isSS4 (sortDedup L) := by
  induction L with | nil => trivial | cons h t ih => exact isSS4_insertSorted h ih

private theorem sortDedup_of_isSS4 {M : List Nat} (h : isSS4 M) : sortDedup M = M := by
  induction M with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t2 =>
      change insertSorted a (sortDedup (b :: t2)) = a :: b :: t2
      rw [ih h.2]; unfold insertSorted; simp [h.1]

private theorem sortDedup_idemp_h4 (L : List Nat) : sortDedup (sortDedup L) = sortDedup L :=
  sortDedup_of_isSS4 (isSS4_sortDedup L)

private theorem isSS4_ext {M1 M2 : List Nat} (h1 : isSS4 M1) (h2 : isSS4 M2)
    (hiff : ∀ u, u ∈ M1 ↔ u ∈ M2) : M1 = M2 := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => rfl
    | cons x _ => exact absurd ((hiff x).mpr (List.Mem.head _)) (by simp)
  | cons x xs ih =>
    cases M2 with
    | nil => exact absurd ((hiff x).mp (List.Mem.head _)) (by simp)
    | cons y ys =>
      have hx : x = y ∨ x ∈ ys := by simpa using (hiff x).mp (List.Mem.head _)
      have hy : y = x ∨ y ∈ xs := by simpa using (hiff y).mpr (List.Mem.head _)
      have hxy : x = y := by
        rcases hx with rfl | hx'; rfl
        rcases hy with rfl | hy'; rfl
        have := isSS4_hd_lt h2 hx'; have := isSS4_hd_lt h1 hy'; omega
      subst hxy; congr 1
      have h1' : isSS4 xs := by cases xs with | nil => trivial | cons _ _ => exact h1.2
      have h2' : isSS4 ys := by cases ys with | nil => trivial | cons _ _ => exact h2.2
      apply ih h1' h2'; intro u; constructor
      · intro hu; have hlt := isSS4_hd_lt h1 hu
        have := (hiff u).mp (List.Mem.tail _ hu); simp only [List.mem_cons] at this
        rcases this with rfl | h'; omega; exact h'
      · intro hu; have hlt := isSS4_hd_lt h2 hu
        have := (hiff u).mpr (List.Mem.tail _ hu); simp only [List.mem_cons] at this
        rcases this with rfl | h'; omega; exact h'

private theorem sortDedup_eq_h4 {A B : List Nat} (h : ∀ u, u ∈ A ↔ u ∈ B) : sortDedup A = sortDedup B :=
  isSS4_ext (isSS4_sortDedup A) (isSS4_sortDedup B) (fun u => by rw [mem_sortDedup_h4, mem_sortDedup_h4, h u])

private theorem length_insertSorted_of_isSS4 (x : Nat) {M : List Nat} (h : isSS4 M) :
    (insertSorted x M).length = if x ∈ M then M.length else M.length + 1 := by
  induction M with
  | nil => simp [insertSorted]
  | cons a t ih =>
    unfold insertSorted
    by_cases hlt : x < a
    · have hnotin : x ∉ a :: t := by
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'; omega
        have := isSS4_hd_lt h hm'; omega
      simp [hlt, hnotin]
    · by_cases heq : x = a
      · subst heq; simp [hlt]
      · have ht : isSS4 t := by cases t with | nil => trivial | cons _ _ => exact h.2
        have iht := ih ht
        by_cases hmt : x ∈ t
        · have hma : x ∈ a :: t := List.Mem.tail _ hmt
          simp [hlt, heq, hma, hmt] at iht ⊢; omega
        · have hma : x ∉ a :: t := by intro hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm'; exact heq rfl; exact hmt hm'
          simp [hlt, heq, hma, hmt] at iht ⊢; omega

private theorem foldl_add_init_h4 (L : List (List Nat)) (init : Int) (g : List Nat → Int) :
    L.foldl (fun acc T => acc + g T) init = init + L.foldl (fun acc T => acc + g T) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons h t ih => simp only [List.foldl_cons, Int.zero_add]; rw [ih (init + g h), ih (g h)]; omega

private theorem sumR_congr_h4 {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    SAHierarchyExact.sumR n f = SAHierarchyExact.sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => unfold SAHierarchyExact.sumR; rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem sumR_add_h4 (n : Nat) (f g : Nat → Int) :
    SAHierarchyExact.sumR n (fun i => f i + g i) = SAHierarchyExact.sumR n f + SAHierarchyExact.sumR n g := by
  induction n with | zero => rfl | succ m ih => unfold SAHierarchyExact.sumR; dsimp only; rw [ih]; omega

private theorem sumR_nonneg_h4 {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ SAHierarchyExact.sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    unfold SAHierarchyExact.sumR
    have h1 := ih (fun i hi => h i (by omega)); have h2 := h m (by omega); omega

private theorem sumR_swap_h4 (n m : Nat) (f : Nat → Nat → Int) :
    SAHierarchyExact.sumR n (fun i => SAHierarchyExact.sumR m (fun j => f i j)) =
    SAHierarchyExact.sumR m (fun j => SAHierarchyExact.sumR n (fun i => f i j)) := by
  induction n with
  | zero =>
    have hz : ∀ k, SAHierarchyExact.sumR k (fun _ => (0 : Int)) = 0 := by
      intro k; induction k with | zero => rfl | succ k' ih => unfold SAHierarchyExact.sumR; rw [ih]; rfl
    exact (hz m).symm
  | succ n' ih =>
    change SAHierarchyExact.sumR n' (fun i => SAHierarchyExact.sumR m (fun j => f i j)) +
        SAHierarchyExact.sumR m (fun j => f n' j) =
      SAHierarchyExact.sumR m (fun j => SAHierarchyExact.sumR n' (fun i => f i j) + f n' j)
    rw [ih, ← sumR_add_h4]

private theorem sumR_delta_h4 (n k : Nat) (hk : k < n) (v : Int) :
    SAHierarchyExact.sumR n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold SAHierarchyExact.sumR; dsimp only
    by_cases hkm : k = m
    · subst hkm
      have hz : SAHierarchyExact.sumR k (fun i => if i = k then v else 0) = 0 := by
        have h0 : SAHierarchyExact.sumR k (fun i => if i = k then v else 0) = SAHierarchyExact.sumR k (fun _ => 0) :=
          sumR_congr_h4 (fun i hi => ite_eq_right (by omega))
        rw [h0]; clear ih hk h0; induction k with | zero => rfl | succ t iht => unfold SAHierarchyExact.sumR; rw [iht]; rfl
      rw [hz, ite_eq_left rfl]; omega
    · rw [ih (by omega), ite_eq_right (Ne.symm hkm)]; omega

private theorem sumR_bijection_h4 (n : Nat) (f g : Nat → Nat) (h : Nat → Int)
    (hf : ∀ i, i < n → f i < n ∧ g (f i) = i)
    (hg : ∀ j, j < n → g j < n ∧ f (g j) = j) :
    SAHierarchyExact.sumR n (fun i => h (f i)) = SAHierarchyExact.sumR n h := by
  have h1 : SAHierarchyExact.sumR n (fun i => h (f i)) =
      SAHierarchyExact.sumR n (fun i => SAHierarchyExact.sumR n (fun j => if j = f i then h j else 0)) := by
    apply sumR_congr_h4; intro i hi
    have hd : SAHierarchyExact.sumR n (fun j => if j = f i then h j else 0) =
        SAHierarchyExact.sumR n (fun j => if j = f i then h (f i) else 0) :=
      sumR_congr_h4 (fun j _ => by
        by_cases e : j = f i
        · subst e; rfl
        · rw [ite_eq_right e, ite_eq_right e])
    rw [hd, sumR_delta_h4 n (f i) (hf i hi).1 (h (f i))]
  rw [h1, sumR_swap_h4]
  apply sumR_congr_h4; intro j hj
  have h2 : SAHierarchyExact.sumR n (fun i => if j = f i then h j else 0) =
      SAHierarchyExact.sumR n (fun i => if i = g j then h j else 0) := by
    apply sumR_congr_h4; intro i hi
    by_cases heq : i = g j
    · subst heq; rw [ite_eq_left (hg j hj).2.symm, ite_eq_left rfl]
    · have hne : j ≠ f i := fun e => heq (by rw [e, (hf i hi).2])
      rw [ite_eq_right hne, ite_eq_right heq]
  rw [h2, sumR_delta_h4 n (g j) (hg j hj).1 (h j)]

private theorem scale_div_le_h4 {g : Int} (hg : 0 < g) {a b : Int} (h : g * a ≤ g * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := Int.lt_of_not_ge hle
    have hmul : g * b < g * a := Int.mul_lt_mul_of_pos_left hgt hg
    omega

/-! ### Section 1. Integral Soundness on `H_4(Z/pZ)` (`p = 7` and `p = 11` Exact Witnesses) -/

private theorem all_sortDedup_eq_h4 (inA : Nat → Bool) (S : List Nat) :
    (sortDedup S).all inA = S.all inA := by
  cases h1 : (sortDedup S).all inA <;> cases h2 : S.all inA
  · rfl
  · exfalso; rw [List.all_eq_false] at h1; obtain ⟨x, hx, hfx⟩ := h1
    exact hfx (List.all_eq_true.mp h2 x ((mem_sortDedup_h4 x S).mp hx))
  · exfalso; rw [List.all_eq_false] at h2; obtain ⟨x, hx, hfx⟩ := h2
    exact hfx (List.all_eq_true.mp h1 x ((mem_sortDedup_h4 x S).mpr hx))
  · rfl

private theorem cycIndicator_prod_h4 (inA : Nat → Bool) (J : List Nat) (f : List Nat → Int)
    (hf : ∀ T, f T = (if T.all inA then 1 else 0) * f []) :
    (cycSubsets J).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * f T) 0 =
    (if J.any inA then 0 else 1) * f [] := by
  have hfold_app : ∀ (L1 L2 : List (List Nat)) (g : List Nat → Int),
      (L1 ++ L2).foldl (fun acc T => acc + g T) 0 =
      L1.foldl (fun acc T => acc + g T) 0 + L2.foldl (fun acc T => acc + g T) 0 := by
    intro L1 L2 g; rw [List.foldl_append, foldl_add_init_h4]
  have hfold_map : ∀ (L : List (List Nat)) (u : Nat) (g : List Nat → Int),
      (L.map (fun T => u :: T)).foldl (fun acc T => acc + g T) 0 =
      L.foldl (fun acc T => acc + g (u :: T)) 0 := by
    intro L u g; induction L with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons, List.foldl_cons, Int.zero_add]; rw [foldl_add_init_h4, foldl_add_init_h4 t (g (u :: h)), ih]
  have hmul_fold : ∀ (L : List (List Nat)) (c : Int) (g : List Nat → Int),
      L.foldl (fun acc T => acc + c * g T) 0 = c * L.foldl (fun acc T => acc + g T) 0 := by
    intro L c g; induction L with
    | nil => simp
    | cons h t iht => simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_init_h4, foldl_add_init_h4 t (g h), iht, Int.mul_add]
  induction J with
  | nil => simp [cycSubsets]
  | cons u us ih =>
    simp only [cycSubsets]; rw [hfold_app, hfold_map]
    have hstep : ∀ T,
        (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * f (u :: T) =
        -(if inA u then 1 else 0) * ((if T.length % 2 == 1 then (-1 : Int) else 1) * f T) := by
      intro T; rw [hf (u :: T), hf T]; simp only [List.length_cons, List.all_cons]
      have hpar : ((T.length + 1) % 2 == 1) = !(T.length % 2 == 1) := by
        have : T.length % 2 = 0 ∨ T.length % 2 = 1 := by omega
        rcases this with h | h <;> simp [Nat.add_mod, h]
      simp only [hpar]
      have hb : ∀ (a b c : Bool) (v : Int),
          (if (!c) = true then (-1 : Int) else 1) * ((if (a && b) = true then 1 else 0) * v) =
          -(if a = true then 1 else 0) * ((if c = true then -1 else 1) * ((if b = true then 1 else 0) * v)) := by
        intro a b c v; cases a <;> cases b <;> cases c <;> simp
      exact hb (inA u) (T.all inA) (T.length % 2 == 1) (f [])
    have heq2 : (cycSubsets us).foldl (fun acc T => acc + (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * f (u :: T)) 0 =
        -(if inA u then (1 : Int) else 0) * (cycSubsets us).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * f T) 0 := by
      rw [← hmul_fold]; congr 1; funext acc T; rw [hstep T]
    rw [heq2, ih]
    cases hu : inA u <;> cases hus : us.any inA <;> simp [hu, hus]
    omega

theorem cyclic_h4_indicator_feasible (p : Nat) (inA : Nat → Bool)
    (hfree : ∀ a d : Nat, a < p → 1 ≤ d → d < p →
      ¬ (inA a = true ∧ inA ((a + d) % p) = true ∧ inA ((a + 2 * d) % p) = true ∧ inA ((a + 3 * d) % p) = true)) :
    CyclicSA3H4Feasible p 1 (cycIndicator inA) := by
  refine ⟨by decide, ?_, rfl, ?_, ?_, ?_⟩
  · intro S; unfold cycIndicator; rw [all_sortDedup_eq_h4]
  · intro S _ h4
    by_cases hall : S.all inA = true
    · exfalso
      rw [List.all_eq_true] at hall
      unfold hasCyclic4AP at h4
      rw [List.any_eq_true] at h4; obtain ⟨a, ha, h4⟩ := h4
      rw [List.any_eq_true] at h4; obtain ⟨d0, hd0, h4⟩ := h4
      rw [List.mem_range] at ha hd0
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h4
      obtain ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩ := h4
      exact hfree a (d0 + 1) ha (by omega) (by omega) ⟨hall _ m0, hall _ m1, hall _ m2, hall _ m3⟩
    · unfold cycIndicator; rw [Bool.eq_false_iff.mpr hall]; rfl
  · intro S _ _; unfold cycIndicator; cases S.all inA <;> decide
  · intro a b I J ha hap hb _ _ _
    let baseTerm (T : List Nat) : Int :=
      3 * cycIndicator inA (sortDedup (I ++ T))
        - cycIndicator inA (sortDedup (b :: sortDedup (I ++ T)))
        - cycIndicator inA (sortDedup (((a + b) % p) :: sortDedup (I ++ T)))
        - cycIndicator inA (sortDedup (((2 * a + b) % p) :: sortDedup (I ++ T)))
        - cycIndicator inA (sortDedup (((3 * a + b) % p) :: sortDedup (I ++ T)))
    have hfac : ∀ T, baseTerm T = (if T.all inA then 1 else 0) * baseTerm [] := by
      intro T; dsimp only [baseTerm]; unfold cycIndicator
      simp only [all_sortDedup_eq_h4, List.all_cons, List.all_append, List.all_nil, Bool.and_true]
      cases I.all inA <;> cases T.all inA <;>
      cases inA b <;> cases inA ((a + b) % p) <;> cases inA ((2 * a + b) % p) <;> cases inA ((3 * a + b) % p) <;> rfl
    have hred := cycIndicator_prod_h4 inA J baseTerm hfac
    change 0 ≤ (cycSubsets J).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * baseTerm T) 0
    rw [hred]
    have hnn : 0 ≤ baseTerm [] := by
      dsimp only [baseTerm]; unfold cycIndicator
      simp only [all_sortDedup_eq_h4, List.all_cons, List.all_append, List.all_nil, Bool.and_true]
      cases h0 : inA b <;> cases h1 : inA ((a + b) % p) <;> cases h2 : inA ((2 * a + b) % p) <;> cases h3 : inA ((3 * a + b) % p)
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · exfalso
        have e1 : (b + a) % p = (a + b) % p := by rw [Nat.add_comm]
        have e2 : (b + 2 * a) % p = (2 * a + b) % p := by rw [Nat.add_comm]
        have e3 : (b + 3 * a) % p = (3 * a + b) % p := by rw [Nat.add_comm]
        rw [← e1] at h1; rw [← e2] at h2; rw [← e3] at h3
        exact hfree b a hb ha hap ⟨h0, h1, h2, h3⟩
    cases J.any inA <;> simp [hnn]

/-! ### Section 2. Universal `Rook(4, 3)` Lower Bound on `H_4(Z/pZ)` (`39 / 73`) -/

def cycRook3H4 (S : List Nat) : Int :=
  match (sortDedup S).length with
  | 0 => 73
  | 1 => 39
  | 2 => 18
  | 3 => 6
  | _ => 0

private theorem length_sortDedup_ge_4 {L : List Nat} {e0 e1 e2 e3 : Nat}
    (h0 : e0 ∈ L) (h1 : e1 ∈ L) (h2 : e2 ∈ L) (h3 : e3 ∈ L)
    (n01 : e0 ≠ e1) (n02 : e0 ≠ e2) (n03 : e0 ≠ e3) (n12 : e1 ≠ e2) (n13 : e1 ≠ e3) (n23 : e2 ≠ e3) :
    4 ≤ (sortDedup L).length := by
  have m0 := (mem_sortDedup_h4 e0 L).mpr h0
  have m1 := (mem_sortDedup_h4 e1 L).mpr h1
  have m2 := (mem_sortDedup_h4 e2 L).mpr h2
  have m3 := (mem_sortDedup_h4 e3 L).mpr h3
  match hM : sortDedup L with
  | [] => rw [hM] at m0; cases m0
  | [a] => rw [hM] at m0 m1; simp at m0 m1; omega
  | [a, b] => rw [hM] at m0 m1 m2; simp at m0 m1 m2; omega
  | [a, b, c] => rw [hM] at m0 m1 m2 m3; simp at m0 m1 m2 m3; omega
  | _ :: _ :: _ :: _ :: _ => simp

private theorem cycRook3H4_eval_step (e0 e1 e2 e3 : Nat)
    (n01 : e0 ≠ e1) (n02 : e0 ≠ e2) (n03 : e0 ≠ e3) (n12 : e1 ≠ e2) (n13 : e1 ≠ e3) (n23 : e2 ≠ e3)
    (I J : List Nat) (hlen : I.length + J.length ≤ 3) :
    0 ≤ (cycSubsets J).foldl (fun acc T =>
      let sgn : Int := if T.length % 2 == 1 then -1 else 1
      let base := sortDedup (I ++ T)
      let term := 3 * cycRook3H4 base
        - cycRook3H4 (sortDedup (e0 :: base))
        - cycRook3H4 (sortDedup (e1 :: base))
        - cycRook3H4 (sortDedup (e2 :: base))
        - cycRook3H4 (sortDedup (e3 :: base))
      acc + sgn * term) 0 := by
  let fR : Nat → Int := fun n => match n with | 0 => 73 | 1 => 39 | 2 => 18 | 3 => 6 | _ => 0
  let tblVal (k hit : Nat) : Int := (3 - (hit : Int)) * fR k - (4 - (hit : Int)) * fR (k + 1)
  let hitE (S : List Nat) : Nat :=
    (if e0 ∈ S then 1 else 0) + (if e1 ∈ S then 1 else 0) + (if e2 ∈ S then 1 else 0) + (if e3 ∈ S then 1 else 0)
  let inE (u : Nat) : Nat := if u = e0 ∨ u = e1 ∨ u = e2 ∨ u = e3 then 1 else 0
  have hterm : ∀ base : List Nat, isSS4 base →
      (3 : Int) * cycRook3H4 base
        - cycRook3H4 (sortDedup (e0 :: base)) - cycRook3H4 (sortDedup (e1 :: base))
        - cycRook3H4 (sortDedup (e2 :: base)) - cycRook3H4 (sortDedup (e3 :: base)) =
      tblVal base.length (hitE base) := by
    intro base hss
    have hsd : sortDedup base = base := sortDedup_of_isSS4 hss
    have l0 : (sortDedup (e0 :: base)).length = if e0 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e0 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS4 e0 hss
    have l1 : (sortDedup (e1 :: base)).length = if e1 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e1 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS4 e1 hss
    have l2 : (sortDedup (e2 :: base)).length = if e2 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e2 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS4 e2 hss
    have l3 : (sortDedup (e3 :: base)).length = if e3 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e3 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS4 e3 hss
    dsimp only [tblVal, hitE, fR]; unfold cycRook3H4
    rw [sortDedup_idemp_h4 (e0 :: base), sortDedup_idemp_h4 (e1 :: base), sortDedup_idemp_h4 (e2 :: base), sortDedup_idemp_h4 (e3 :: base), hsd, l0, l1, l2, l3]
    by_cases c0 : e0 ∈ base <;> by_cases c1 : e1 ∈ base <;> by_cases c2 : e2 ∈ base <;> by_cases c3 : e3 ∈ base <;>
    simp only [c0, c1, c2, c3, ite_true, ite_false] <;>
    (cases base.length with
      | zero => decide
      | succ n1 => cases n1 with
        | zero => decide
        | succ n2 => cases n2 with
          | zero => decide
          | succ n3 => cases n3 with | zero => decide | succ _ => simp)
  -- Check hitE S <= (sortDedup S).length via cardinality of subset of S!
  have hhit_le_len : ∀ S : List Nat, hitE S ≤ (sortDedup S).length := by
    intro S
    -- Filter sortDedup S by (· == e0 || · == e1 || · == e2 || · == e3)? Even simpler: check <= 3 via distinctness!
    have hcount_in : ∀ (L : List Nat), isSS4 L →
        (if e0 ∈ L then 1 else 0) + (if e1 ∈ L then 1 else 0) + (if e2 ∈ L then 1 else 0) + (if e3 ∈ L then 1 else 0) ≤ L.length := by
      intro L hss; induction L with
      | nil => simp
      | cons x xs ih =>
        have hxs : isSS4 xs := by cases xs with | nil => trivial | cons _ _ => exact hss.2
        have hlt_xs : ∀ u ∈ xs, x < u := fun u hu => isSS4_hd_lt hss hu
        have ih' := ih hxs
        have hnx : x ∉ xs := fun hm => by have := hlt_xs x hm; omega
        by_cases p0 : x = e0
        · subst p0; simp only [List.mem_cons, hnx, or_false, n01.symm, n02.symm, n03.symm, false_or, ite_true, List.length_cons] at ih' ⊢; omega
        · by_cases p1 : x = e1
          · subst p1; simp only [List.mem_cons, hnx, or_false, n01, n12.symm, n13.symm, false_or, ite_true, List.length_cons] at ih' ⊢; omega
          · by_cases p2 : x = e2
            · subst p2; simp only [List.mem_cons, hnx, or_false, n02, n12, n23.symm, false_or, ite_true, List.length_cons] at ih' ⊢; omega
            · by_cases p3 : x = e3
              · subst p3; simp only [List.mem_cons, hnx, or_false, n03, n13, n23, false_or, ite_true, List.length_cons] at ih' ⊢; omega
              · simp only [List.mem_cons, Ne.symm p0, Ne.symm p1, Ne.symm p2, Ne.symm p3, false_or, List.length_cons]; omega
    have h := hcount_in (sortDedup S) (isSS4_sortDedup S)
    dsimp only [hitE]; simp only [mem_sortDedup_h4] at h; exact h
  let F (S : List Nat) : Int :=
    3 * cycRook3H4 (sortDedup S) - cycRook3H4 (sortDedup (e0 :: sortDedup S))
      - cycRook3H4 (sortDedup (e1 :: sortDedup S)) - cycRook3H4 (sortDedup (e2 :: sortDedup S))
      - cycRook3H4 (sortDedup (e3 :: sortDedup S))
  have hF_tbl : ∀ S, F S = tblVal (sortDedup S).length (hitE S) := by
    intro S; dsimp only [F]; rw [hterm (sortDedup S) (isSS4_sortDedup S)]
    dsimp only [hitE]; simp only [mem_sortDedup_h4]
  have hdup_zero : ∀ (I' J' : List Nat) (u : Nat), u ∈ I' →
      (cycSubsets (u :: J')).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ T)) 0 = 0 := by
    intro I' J' u hu
    have hfold_app : ∀ (L1 L2 : List (List Nat)) (g : List Nat → Int),
        (L1 ++ L2).foldl (fun acc T => acc + g T) 0 = L1.foldl (fun acc T => acc + g T) 0 + L2.foldl (fun acc T => acc + g T) 0 := by
      intro L1 L2 g; rw [List.foldl_append, foldl_add_init_h4]
    have hfold_map : ∀ (L : List (List Nat)) (g : List Nat → Int),
        (L.map (fun T => u :: T)).foldl (fun acc T => acc + g T) 0 = L.foldl (fun acc T => acc + g (u :: T)) 0 := by
      intro L g; induction L with
      | nil => rfl
      | cons h t ih => simp only [List.map_cons, List.foldl_cons, Int.zero_add]; rw [foldl_add_init_h4, foldl_add_init_h4 t (g (u :: h)), ih]
    simp only [cycSubsets]; rw [hfold_app, hfold_map]
    have hneg : ∀ T, (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ (u :: T)) =
        -((if T.length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ T)) := by
      intro T
      have hFe : F (I' ++ (u :: T)) = F (I' ++ T) := by
        dsimp only [F]
        have heq : sortDedup (I' ++ u :: T) = sortDedup (I' ++ T) :=
          sortDedup_eq_h4 (fun w => by
            simp only [List.mem_append, List.mem_cons]
            constructor
            · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hu; exact Or.inr h
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h))
        rw [heq]
      have hpar : ((u :: T).length % 2 == 1) = !(T.length % 2 == 1) := by
        simp only [List.length_cons]; have : T.length % 2 = 0 ∨ T.length % 2 = 1 := by omega
        rcases this with h | h <;> simp [Nat.add_mod, h]
      rw [hFe, hpar]; cases T.length % 2 == 1 <;> simp
    have hsum_neg : ∀ (L : List (List Nat)) (g : List Nat → Int),
        L.foldl (fun acc T => acc + -(g T)) 0 = -(L.foldl (fun acc T => acc + g T) 0) := by
      intro L g; induction L with
      | nil => rfl
      | cons h t ih => simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_init_h4, foldl_add_init_h4 t (g h), ih]; omega
    have hrew : (cycSubsets J').foldl (fun acc T => acc + (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ (u :: T))) 0 =
        (cycSubsets J').foldl (fun acc T => acc + -((if T.length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ T))) 0 := by
      congr 1; funext acc T; rw [hneg T]
    rw [hrew, hsum_neg]; omega
  -- Fast finite decidable checks for tblVal 0..3 inequalities!
  have htbl0_b : ∀ k hit : Nat, k ≤ 3 → hit ≤ k → 0 ≤ tblVal k hit := by
    have hdec : (List.range 4).all (fun k => (List.range (k + 1)).all (fun hit => decide (0 ≤ tblVal k hit))) = true := by decide
    intro k hit hk hle
    rw [List.all_eq_true] at hdec
    have h1 := hdec k (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    exact of_decide_eq_true (h1 hit (List.mem_range.mpr (by omega)))
  have htbl1_b : ∀ k hit d0 : Nat, k ≤ 2 → hit ≤ k → d0 ≤ 1 → 0 ≤ tblVal k hit - tblVal (k + 1) (hit + d0) := by
    have hdec : (List.range 3).all (fun k => (List.range (k + 1)).all (fun hit => (List.range 2).all (fun d0 =>
      decide (0 ≤ tblVal k hit - tblVal (k + 1) (hit + d0))))) = true := by decide
    intro k hit d0 hk hle hd
    rw [List.all_eq_true] at hdec; have h1 := hdec k (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1; have h2 := h1 hit (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2; exact of_decide_eq_true (h2 d0 (List.mem_range.mpr (by omega)))
  have htbl2_b : ∀ k hit d0 d1 : Nat, k ≤ 1 → hit ≤ k → d0 ≤ 1 → d1 ≤ 1 →
      0 ≤ tblVal k hit - tblVal (k + 1) (hit + d0) - tblVal (k + 1) (hit + d1) + tblVal (k + 2) (hit + d0 + d1) := by
    have hdec : (List.range 2).all (fun k => (List.range (k + 1)).all (fun hit => (List.range 2).all (fun d0 => (List.range 2).all (fun d1 =>
      decide (0 ≤ tblVal k hit - tblVal (k + 1) (hit + d0) - tblVal (k + 1) (hit + d1) + tblVal (k + 2) (hit + d0 + d1)))))) = true := by decide
    intro k hit d0 d1 hk hle hd0 hd1
    rw [List.all_eq_true] at hdec; have h1 := hdec k (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1; have h2 := h1 hit (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2; have h3 := h2 d0 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h3; exact of_decide_eq_true (h3 d1 (List.mem_range.mpr (by omega)))
  have htbl3_b : ∀ d0 d1 d2 : Nat, d0 ≤ 1 → d1 ≤ 1 → d2 ≤ 1 →
      0 ≤ tblVal 0 0 - tblVal 1 d0 - tblVal 1 d1 - tblVal 1 d2
        + tblVal 2 (d0 + d1) + tblVal 2 (d0 + d2) + tblVal 2 (d1 + d2) - tblVal 3 (d0 + d1 + d2) := by
    have hdec : (List.range 2).all (fun d0 => (List.range 2).all (fun d1 => (List.range 2).all (fun d2 =>
      decide (0 ≤ tblVal 0 0 - tblVal 1 d0 - tblVal 1 d1 - tblVal 1 d2
        + tblVal 2 (d0 + d1) + tblVal 2 (d0 + d2) + tblVal 2 (d1 + d2) - tblVal 3 (d0 + d1 + d2))))) = true := by decide
    intro d0 d1 d2 hd0 hd1 hd2
    rw [List.all_eq_true] at hdec; have h1 := hdec d0 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1; have h2 := h1 d1 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2; exact of_decide_eq_true (h2 d2 (List.mem_range.mpr (by omega)))
  have hhit_add : ∀ (S : List Nat) (u : Nat), u ∉ S → hitE (S ++ [u]) = hitE S + inE u := by
    intro S u hu; dsimp only [hitE, inE]
    by_cases c0 : u = e0
    · subst c0; simp [hu, n01, n02, n03, n01.symm, n02.symm, n03.symm]; omega
    · by_cases c1 : u = e1
      · subst c1; simp [hu, n01, n12, n13, n01.symm, n12.symm, n13.symm]; omega
      · by_cases c2 : u = e2
        · subst c2; simp [hu, n02, n12, n23, n02.symm, n12.symm, n23.symm]; omega
        · by_cases c3 : u = e3
          · subst c3; simp [hu, n03, n13, n23, n03.symm, n13.symm, n23.symm]
          · simp [c0, c1, c2, c3, Ne.symm c0, Ne.symm c1, Ne.symm c2, Ne.symm c3]
  have hlen_add : ∀ (S : List Nat) (u : Nat), u ∉ S → (sortDedup (S ++ [u])).length = (sortDedup S).length + 1 := by
    intro S u hu
    have heq : sortDedup (S ++ [u]) = sortDedup (u :: sortDedup S) :=
      sortDedup_eq_h4 (fun w => by simp [mem_sortDedup_h4, Or.comm])
    rw [heq]; change (insertSorted u (sortDedup (sortDedup S))).length = (sortDedup S).length + 1
    rw [sortDedup_idemp_h4, length_insertSorted_of_isSS4 u (isSS4_sortDedup S)]
    have hu' : u ∉ sortDedup S := fun hm => hu ((mem_sortDedup_h4 u S).mp hm)
    rw [ite_eq_right hu']
  have hinE_le1 : ∀ u, inE u ≤ 1 := by intro u; dsimp only [inE]; split <;> omega
  have hmod0 : ((0 : Nat) % 2 == 1) = false := rfl
  have hmod1 : ((0 + 1 : Nat) % 2 == 1) = true := rfl
  have hmk1 : ∀ u, F [u] = tblVal 1 (inE u) := by
    intro u; have h1 : [u] = [] ++ [u] := rfl
    rw [h1, hF_tbl, hlen_add [] u (by simp), hhit_add [] u (by simp)]
    simp only [show (sortDedup []).length = 0 from rfl, show hitE [] = 0 from rfl, Nat.zero_add]
  have hmk2 : ∀ u v, u ≠ v → F [u, v] = tblVal 2 (inE u + inE v) := by
    intro u v huv; have h1 : [u, v] = ([] ++ [u]) ++ [v] := rfl
    have h2 : v ∉ [] ++ [u] := by simp [Ne.symm huv]
    rw [h1, hF_tbl, hlen_add _ v h2, hlen_add [] u (by simp), hhit_add _ v h2, hhit_add [] u (by simp)]
    simp only [show (sortDedup []).length = 0 from rfl, show hitE [] = 0 from rfl, Nat.zero_add]
  have hcs2 : ∀ a b : Nat, cycSubsets [a, b] = [[], [b], [a], [a, b]] := fun _ _ => rfl
  have hcs3 : ∀ a b c : Nat, cycSubsets [a, b, c] = [[], [c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]] := fun _ _ _ => rfl
  have hlenI : (sortDedup I).length ≤ I.length := length_sortDedup_le_h4 I
  change 0 ≤ (cycSubsets J).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I ++ T)) 0
  match J with
  | [] =>
    simp only [cycSubsets, List.foldl_cons, List.foldl_nil, List.length_nil, List.append_nil, Int.zero_add,
               hmod0, Bool.false_eq_true, ite_false, Int.one_mul]
    rw [hF_tbl]
    exact htbl0_b (sortDedup I).length (hitE I) (by simp at hlen; omega) (hhit_le_len I)
  | [j0] =>
    by_cases hj0 : j0 ∈ I
    · rw [hdup_zero I [] j0 hj0]; exact Int.le_refl 0
    · simp only [cycSubsets, List.map_cons, List.map_nil, List.cons_append, List.append_nil, List.nil_append,
                 List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, Int.zero_add,
                 hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
      have h0 : F I = tblVal (sortDedup I).length (hitE I) := hF_tbl I
      have h1 : F (I ++ [j0]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j0) := by
        rw [hF_tbl, hlen_add I j0 hj0, hhit_add I j0 hj0]
      have hb := htbl1_b (sortDedup I).length (hitE I) (inE j0) (by simp at hlen; omega) (hhit_le_len I) (hinE_le1 j0)
      rw [h0, h1]; omega
  | [j0, j1] =>
    by_cases hj0 : j0 ∈ I
    · rw [hdup_zero I [j1] j0 hj0]; exact Int.le_refl 0
    · by_cases hj1 : j1 ∈ I
      · have hcomm : (cycSubsets [j0, j1]).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I ++ T)) 0 =
            (cycSubsets [j1, j0]).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I ++ T)) 0 := by
          rw [hcs2, hcs2]
          simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.append_nil, Int.zero_add,
                     hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
          have h2 : F (I ++ [j0, j1]) = F (I ++ [j1, j0]) := by
            dsimp only [F]
            have hs : sortDedup (I ++ [j0, j1]) = sortDedup (I ++ [j1, j0]) :=
              sortDedup_eq_h4 (fun w => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                constructor <;> (rintro (h | h | h) <;> simp [h]))
            rw [hs]
          rw [h2]; omega
        rw [hcomm, hdup_zero I [j0] j1 hj1]; exact Int.le_refl 0
      · by_cases heq01 : j0 = j1
        · subst heq01
          rw [hcs2]
          simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.append_nil, Int.zero_add,
                     hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
          have h2 : F (I ++ [j0, j0]) = F (I ++ [j0]) := by
            dsimp only [F]; have hs : sortDedup (I ++ [j0, j0]) = sortDedup (I ++ [j0]) := sortDedup_eq_h4 (fun w => by simp); rw [hs]
          rw [h2]
          have h0 : F I = tblVal (sortDedup I).length (hitE I) := hF_tbl I
          have h1 : F (I ++ [j0]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j0) := by
            rw [hF_tbl, hlen_add I j0 hj0, hhit_add I j0 hj0]
          have hb := htbl1_b (sortDedup I).length (hitE I) (inE j0) (by simp at hlen; omega) (hhit_le_len I) (hinE_le1 j0)
          rw [h0, h1]; omega
        · rw [hcs2]
          simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.append_nil, Int.zero_add,
                     hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
          have hj1' : j1 ∉ I ++ [j0] := by simp [hj1, Ne.symm heq01]
          have h0 : F I = tblVal (sortDedup I).length (hitE I) := hF_tbl I
          have h1a : F (I ++ [j0]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j0) := by
            rw [hF_tbl, hlen_add I j0 hj0, hhit_add I j0 hj0]
          have h1b : F (I ++ [j1]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j1) := by
            rw [hF_tbl, hlen_add I j1 hj1, hhit_add I j1 hj1]
          have h2 : F (I ++ [j0, j1]) = tblVal ((sortDedup I).length + 2) (hitE I + inE j0 + inE j1) := by
            have : I ++ [j0, j1] = (I ++ [j0]) ++ [j1] := by simp
            rw [this, hF_tbl, hlen_add _ j1 hj1', hlen_add I j0 hj0, hhit_add _ j1 hj1', hhit_add I j0 hj0]
          have hb := htbl2_b (sortDedup I).length (hitE I) (inE j0) (inE j1) (by simp at hlen; omega) (hhit_le_len I) (hinE_le1 j0) (hinE_le1 j1)
          rw [h0, h1a, h1b, h2]; omega
  | [j0, j1, j2] =>
    have hI : I = [] := by cases I with | nil => rfl | cons _ _ => simp at hlen
    subst hI
    have h0 : F [] = tblVal 0 0 := by rw [hF_tbl]; rfl
    rw [hcs3]
    simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.nil_append, Int.zero_add,
               hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
    by_cases e01 : j0 = j1
    · subst e01
      have ea : F [j0, j0] = F [j0] := by dsimp only [F]; have h : sortDedup [j0, j0] = sortDedup [j0] := sortDedup_eq_h4 (fun w => by simp); rw [h]
      have eb : F [j0, j0, j2] = F [j0, j2] := by dsimp only [F]; have h : sortDedup [j0, j0, j2] = sortDedup [j0, j2] := sortDedup_eq_h4 (fun w => by simp); rw [h]
      rw [ea, eb]
      by_cases e02 : j0 = j2
      · subst e02; rw [ea, h0, hmk1 j0]
        have hle := htbl1_b 0 0 (inE j0) (by omega) (by omega) (hinE_le1 j0); simp only [Nat.zero_add] at hle; omega
      · rw [h0, hmk1 j0, hmk1 j2, hmk2 j0 j2 e02]
        have hle := htbl2_b 0 0 (inE j0) (inE j2) (by omega) (by omega) (hinE_le1 j0) (hinE_le1 j2); simp only [Nat.zero_add] at hle; omega
    · by_cases e02 : j0 = j2
      · subst e02
        have ea : F [j0, j0] = F [j0] := by dsimp only [F]; have h : sortDedup [j0, j0] = sortDedup [j0] := sortDedup_eq_h4 (fun w => by simp); rw [h]
        have eb : F [j0, j1, j0] = F [j0, j1] := by
          dsimp only [F]; have h : sortDedup [j0, j1, j0] = sortDedup [j0, j1] := sortDedup_eq_h4 (fun w => by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl) <;> simp)
          rw [h]
        have ec : F [j1, j0] = F [j0, j1] := by
          dsimp only [F]; have h : sortDedup [j1, j0] = sortDedup [j0, j1] := sortDedup_eq_h4 (fun w => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm); rw [h]
        rw [ea, eb, ec, h0, hmk1 j0, hmk1 j1, hmk2 j0 j1 e01]
        have hle := htbl2_b 0 0 (inE j0) (inE j1) (by omega) (by omega) (hinE_le1 j0) (hinE_le1 j1); simp only [Nat.zero_add] at hle; omega
      · by_cases e12 : j1 = j2
        · subst e12
          have ea : F [j1, j1] = F [j1] := by dsimp only [F]; have h : sortDedup [j1, j1] = sortDedup [j1] := sortDedup_eq_h4 (fun w => by simp); rw [h]
          have eb : F [j0, j1, j1] = F [j0, j1] := by dsimp only [F]; have h : sortDedup [j0, j1, j1] = sortDedup [j0, j1] := sortDedup_eq_h4 (fun w => by simp); rw [h]
          rw [ea, eb, h0, hmk1 j0, hmk1 j1, hmk2 j0 j1 e01]
          have hle := htbl2_b 0 0 (inE j0) (inE j1) (by omega) (by omega) (hinE_le1 j0) (hinE_le1 j1); simp only [Nat.zero_add] at hle; omega
        · have h3abc : F [j0, j1, j2] = tblVal 3 (inE j0 + inE j1 + inE j2) := by
            have h1 : [j0, j1, j2] = (([] ++ [j0]) ++ [j1]) ++ [j2] := rfl
            have h2a : j2 ∉ ([] ++ [j0]) ++ [j1] := by simp [Ne.symm e02, Ne.symm e12]
            have h2b : j1 ∉ [] ++ [j0] := by simp [Ne.symm e01]
            rw [h1, hF_tbl, hlen_add _ j2 h2a, hlen_add _ j1 h2b, hlen_add [] j0 (by simp),
                hhit_add _ j2 h2a, hhit_add _ j1 h2b, hhit_add [] j0 (by simp)]
            simp only [show (sortDedup []).length = 0 from rfl, show hitE [] = 0 from rfl, Nat.zero_add]
          rw [h0, hmk1 j0, hmk1 j1, hmk1 j2, hmk2 j0 j1 e01, hmk2 j0 j2 e02, hmk2 j1 j2 e12, h3abc]
          have hle := htbl3_b (inE j0) (inE j1) (inE j2) (hinE_le1 j0) (hinE_le1 j1) (hinE_le1 j2)
          omega
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

theorem cyclic_h4_rook3_feasible (p : Nat) (hp : 5 ≤ p) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    CyclicSA3H4Feasible p 73 cycRook3H4 ∧
    SAHierarchyExact.sumR p (fun i => cycRook3H4 [i]) = 39 * (p : Int) := by
  have hshift_ne : ∀ (x c : Nat), x < p → 1 ≤ c → c < p → x ≠ (c + x) % p := by
    intro x c hx hc1 hcp e
    by_cases hlt : c + x < p
    · rw [Nat.mod_eq_of_lt hlt] at e; omega
    · have h := Nat.add_mod_right (c + x - p) p
      have hlt' : c + x - p < p := by omega
      rw [show c + x - p + p = c + x from by omega, Nat.mod_eq_of_lt hlt'] at h
      rw [h] at e; omega
  have hmult_nz : ∀ (m a : Nat), (m = 1 ∨ m = 2 ∨ m = 3) → 1 ≤ a → a < p → 1 ≤ (m * a) % p := by
    have hsub1 : ∀ u, p ≤ u → u < 2 * p → u % p = u - p := by
      intro u hge hlt; have h := Nat.add_mod_right (u - p) p; have hlt' : u - p < p := by omega
      rw [show u - p + p = u from by omega, Nat.mod_eq_of_lt hlt'] at h; exact h
    have hsub2 : ∀ u, 2 * p ≤ u → u < 3 * p → u % p = u - 2 * p := by
      intro u hge hlt; have h := Nat.add_mul_mod_self_left (u - 2 * p) p 2; have hlt' : u - 2 * p < p := by omega
      rw [show u - 2 * p + p * 2 = u from by omega, Nat.mod_eq_of_lt hlt'] at h; exact h
    intro m a hm ha1 hap
    have hne : (m * a) % p ≠ 0 := by
      intro h0
      rcases hm with rfl | rfl | rfl
      · rw [Nat.one_mul, Nat.mod_eq_of_lt hap] at h0; omega
      · by_cases hlt1 : 2 * a < p
        · rw [Nat.mod_eq_of_lt hlt1] at h0; omega
        · rw [hsub1 (2 * a) (by omega) (by omega)] at h0; omega
      · by_cases hlt1 : 3 * a < p
        · rw [Nat.mod_eq_of_lt hlt1] at h0; omega
        · by_cases hlt2 : 3 * a < 2 * p
          · rw [hsub1 (3 * a) (by omega) (by omega)] at h0; omega
          · rw [hsub2 (3 * a) (by omega) (by omega)] at h0; omega
    omega
  have h4dist : ∀ (a b : Nat), 1 ≤ a → a < p → b < p →
      b ≠ (a + b) % p ∧ b ≠ (2 * a + b) % p ∧ b ≠ (3 * a + b) % p ∧
      (a + b) % p ≠ (2 * a + b) % p ∧ (a + b) % p ≠ (3 * a + b) % p ∧ (2 * a + b) % p ≠ (3 * a + b) % p := by
    intro a b ha1 hap hb
    have hstep_ne : ∀ (c x : Nat), 1 ≤ c → c < p → x < p → x ≠ (c + x) % p := fun c x hc1 hcp hx => hshift_ne x c hx hc1 hcp
    have hm1 := hmult_nz 1 a (Or.inl rfl) ha1 hap
    have hm2 := hmult_nz 2 a (Or.inr (Or.inl rfl)) ha1 hap
    have hm3 := hmult_nz 3 a (Or.inr (Or.inr rfl)) ha1 hap
    have hl1 : (1 * a) % p < p := Nat.mod_lt _ (by omega)
    have hl2 : (2 * a) % p < p := Nat.mod_lt _ (by omega)
    have hl3 : (3 * a) % p < p := Nat.mod_lt _ (by omega)
    have eq1 : (a + b) % p = ((1 * a) % p + b) % p := (show ((1 * a) % p + b) % p = (a + b) % p by rw [Nat.one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
    have eq2 : (2 * a + b) % p = ((2 * a) % p + b) % p := (show ((2 * a) % p + b) % p = (2 * a + b) % p by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
    have eq3 : (3 * a + b) % p = ((3 * a) % p + b) % p := (show ((3 * a) % p + b) % p = (3 * a + b) % p by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
    have eq12 : (2 * a + b) % p = (a + (a + b) % p) % p := (show (a + (a + b) % p) % p = (2 * a + b) % p by rw [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, show a + (a + b) = 2 * a + b from by omega]).symm
    have eq13 : (3 * a + b) % p = ((2 * a) % p + (a + b) % p) % p := (show ((2 * a) % p + (a + b) % p) % p = (3 * a + b) % p by rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, show 2 * a + (a + b) = 3 * a + b from by omega]).symm
    have eq23 : (3 * a + b) % p = (a + (2 * a + b) % p) % p := (show (a + (2 * a + b) % p) % p = (3 * a + b) % p by rw [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, show a + (2 * a + b) = 3 * a + b from by omega]).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eq1]; exact hstep_ne _ b hm1 hl1 hb
    · rw [eq2]; exact hstep_ne _ b hm2 hl2 hb
    · rw [eq3]; exact hstep_ne _ b hm3 hl3 hb
    · rw [eq12]; exact hstep_ne a _ ha1 hap (Nat.mod_lt _ (by omega))
    · rw [eq13]; exact hstep_ne _ _ hm2 hl2 (Nat.mod_lt _ (by omega))
    · rw [eq23]; exact hstep_ne a _ ha1 hap (Nat.mod_lt _ (by omega))
  refine ⟨⟨by decide, ?_, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro S; unfold cycRook3H4; rw [sortDedup_idemp_h4]
  · intro S _ h4
    unfold hasCyclic4AP at h4
    rw [List.any_eq_true] at h4; obtain ⟨b, hb, h4⟩ := h4
    rw [List.any_eq_true] at h4; obtain ⟨d0, hd0, h4⟩ := h4
    rw [List.mem_range] at hb hd0
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h4
    obtain ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩ := h4
    have hd := h4dist (d0 + 1) b (by omega) (by omega) hb
    rw [Nat.add_comm b (d0 + 1)] at m1
    rw [Nat.add_comm b (2 * (d0 + 1))] at m2
    rw [Nat.add_comm b (3 * (d0 + 1))] at m3
    have hge := length_sortDedup_ge_4 m0 m1 m2 m3 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
    unfold cycRook3H4
    cases h : (sortDedup S).length with
    | zero => omega
    | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => cases n3 with | zero => omega | succ _ => rfl
  · intro S _ _; unfold cycRook3H4
    cases (sortDedup S).length with
    | zero => decide | succ n1 => cases n1 with | zero => decide | succ n2 => cases n2 with | zero => decide | succ n3 => cases n3 with | zero => decide | succ _ => exact Int.le_refl 0
  · intro a b I J ha hap hb _ _ hlen
    have hd := h4dist a b ha hap hb
    exact cycRook3H4_eval_step b ((a + b) % p) ((2 * a + b) % p) ((3 * a + b) % p) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 I J hlen
  · have hconst : ∀ n, SAHierarchyExact.sumR n (fun i => cycRook3H4 [i]) = 39 * (n : Int) := by
      intro n; induction n with
      | zero => rfl
      | succ m ih =>
        unfold SAHierarchyExact.sumR; dsimp only; rw [ih]
        have : cycRook3H4 [m] = 39 := rfl
        rw [this]; omega
    exact hconst p

/-! ### Section 3. `AGL(1, F_p)` Orbit Averaging & Certified 4-AP Dual Checker -/

private def hasModInvs4 (p : Nat) : Bool :=
  (List.range (p - 1)).all (fun a0 =>
    let a := a0 + 1
    (List.range (p - 1)).any (fun i0 => (a * (i0 + 1)) % p == 1))

private theorem exists_mod_inv_h4 {p : Nat} (hp : 2 ≤ p) (hinv : hasModInvs4 p = true) {a : Nat} (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ inv : Nat, 1 ≤ inv ∧ inv < p ∧ (a * inv) % p = 1 := by
  unfold hasModInvs4 at hinv; rw [List.all_eq_true] at hinv
  have h1 := hinv (a - 1) (List.mem_range.mpr (by omega))
  rw [List.any_eq_true] at h1; obtain ⟨i0, hi0, heq⟩ := h1
  rw [List.mem_range] at hi0; simp only [beq_iff_eq] at heq
  refine ⟨i0 + 1, by omega, by omega, ?_⟩
  have h1 : a - 1 + 1 = a := by omega
  rwa [h1] at heq

private theorem affMap_comp_h4 (p a1 b1 a2 b2 : Nat) (S : List Nat) :
    affMap p a1 b1 (affMap p a2 b2 S) = affMap p ((a1 * a2) % p) ((a1 * b2 + b1) % p) S := by
  unfold affMap; apply sortDedup_eq_h4; intro u
  simp only [List.mem_map, mem_sortDedup_h4]
  have he : ∀ x, (a1 * ((a2 * x + b2) % p) + b1) % p = (((a1 * a2) % p) * x + (a1 * b2 + b1) % p) % p := by
    intro x
    have e1 : (a1 * ((a2 * x + b2) % p) + b1) % p = (a1 * (a2 * x + b2) + b1) % p := by
      rw [Nat.add_mod, Nat.mul_mod a1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have e2 : (((a1 * a2) % p) * x + (a1 * b2 + b1) % p) % p = (a1 * (a2 * x + b2) + b1) % p := by
      rw [Nat.add_mod, Nat.mul_mod ((a1 * a2) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a1 * a2 * x + (a1 * b2 + b1) = a1 * (a2 * x + b2) + b1 := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      rw [this]
    rw [e1, e2]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (he x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨(a2 * x + b2) % p, ⟨x, hx, rfl⟩, he x⟩

private theorem ybar_empty_h4 (p D : Nat) (y : List Nat → Int) (he : y [] = (D : Int)) :
    ybar p y [] = ((p - 1 : Nat) : Int) * (p : Int) * (D : Int) := by
  unfold ybar
  have hconst : ∀ n (c : Int), SAHierarchyExact.sumR n (fun _ => c) = (n : Int) * c := by
    intro n c; induction n with
    | zero => simp [SAHierarchyExact.sumR]
    | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; simp only [Int.natCast_add, Int.add_mul]; omega
  have hin : ∀ a0, SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [])) = (p : Int) * (D : Int) := by
    intro a0
    have : SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [])) = SAHierarchyExact.sumR p (fun _ => (D : Int)) :=
      sumR_congr_h4 (fun _ _ => by unfold affMap; simp [sortDedup, he])
    rw [this, hconst]
  rw [sumR_congr_h4 (fun a0 _ => hin a0), hconst, Int.mul_assoc]

private theorem ybar_singleton_h4 (p : Nat) (y : List Nat → Int) :
    ybar p y [0] = ((p - 1 : Nat) : Int) * SAHierarchyExact.sumR p (fun x => y [x]) := by
  unfold ybar
  have hconst : ∀ n (c : Int), SAHierarchyExact.sumR n (fun _ => c) = (n : Int) * c := by
    intro n c; induction n with
    | zero => simp [SAHierarchyExact.sumR]
    | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; simp only [Int.natCast_add, Int.add_mul]; omega
  have hin : ∀ a0, SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [0])) = SAHierarchyExact.sumR p (fun x => y [x]) := by
    intro a0; apply sumR_congr_h4; intro b hb; unfold affMap; simp [sortDedup, insertSorted, Nat.mod_eq_of_lt hb]
  rw [sumR_congr_h4 (fun a0 _ => hin a0), hconst]

private theorem ybar_affMap_eq_h4 {p : Nat} (hp : 2 ≤ p) (hinv : hasModInvs4 p = true)
    (y : List Nat → Int) {a b : Nat} (ha1 : 1 ≤ a) (hap : a < p) (_hb : b < p) (S : List Nat) :
    ybar p y (affMap p a b S) = ybar p y S := by
  obtain ⟨inv, hinv1, hinvp, hainv⟩ := exists_mod_inv_h4 hp hinv ha1 hap
  unfold ybar
  have hshift : ∀ a0, a0 < p - 1 →
      SAHierarchyExact.sumR p (fun b' => y (affMap p (a0 + 1) b' (affMap p a b S))) =
      SAHierarchyExact.sumR p (fun b'' => y (affMap p (((a0 + 1) * a) % p) b'' S)) := by
    intro a0 _
    have hc : SAHierarchyExact.sumR p (fun b' => y (affMap p (a0 + 1) b' (affMap p a b S))) =
        SAHierarchyExact.sumR p (fun b' => y (affMap p (((a0 + 1) * a) % p) (((a0 + 1) * b + b') % p) S)) :=
      sumR_congr_h4 (fun b' _ => by rw [affMap_comp_h4])
    rw [hc]
    let shift := ((a0 + 1) * b) % p
    have hsh : shift < p := Nat.mod_lt _ (by omega)
    have hrew : SAHierarchyExact.sumR p (fun b' => y (affMap p (((a0 + 1) * a) % p) (((a0 + 1) * b + b') % p) S)) =
        SAHierarchyExact.sumR p (fun b' => y (affMap p (((a0 + 1) * a) % p) ((shift + b') % p) S)) := by
      apply sumR_congr_h4; intro b' _
      have : ((a0 + 1) * b + b') % p = (shift + b') % p :=
        (show (shift + b') % p = ((a0 + 1) * b + b') % p by dsimp only [shift]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
      rw [this]
    rw [hrew]
    apply sumR_bijection_h4 p (fun b' => (shift + b') % p) (fun b'' => (b'' + (p - shift)) % p)
      (fun b'' => y (affMap p (((a0 + 1) * a) % p) b'' S))
    · intro i hi; refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : shift + i + (p - shift) = i + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · intro j hj; refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hmodR : (shift + (j + (p - shift)) % p) % p = (shift + (j + (p - shift))) % p := by
        rw [Nat.add_mod shift, Nat.mod_mod (j + (p - shift)) p, ← Nat.add_mod]
      have hsum : shift + (j + (p - shift)) = j + p := by omega
      rw [hmodR, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [sumR_congr_h4 hshift]
  have hnz : ∀ x, 1 ≤ x → x < p → ∀ c, 1 ≤ c → c < p → (∃ ci, (c * ci) % p = 1) → 1 ≤ (x * c) % p := by
    intro x hx1 hxp c _ _ ⟨ci, hci⟩
    by_cases hz : (x * c) % p = 0
    · exfalso
      have h1 : (x * (c * ci)) % p = x % p := by rw [Nat.mul_mod, hci, Nat.mul_one, Nat.mod_mod]
      have h2 : (x * (c * ci)) % p = ((x * c) % p * ci) % p :=
        (show ((x * c) % p * ci) % p = (x * (c * ci)) % p by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]).symm
      rw [hz, Nat.zero_mul, Nat.zero_mod] at h2; rw [h2, Nat.mod_eq_of_lt hxp] at h1; omega
    · omega
  have hfa : ∀ a0, a0 < p - 1 → (((a0 + 1) * a) % p - 1) + 1 = ((a0 + 1) * a) % p := by
    intro a0 ha0; have := hnz (a0 + 1) (by omega) (by omega) a ha1 hap ⟨inv, hainv⟩; omega
  have hrew2 : SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b'' => y (affMap p (((a0 + 1) * a) % p) b'' S))) =
      SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b'' => y (affMap p ((((a0 + 1) * a) % p - 1) + 1) b'' S))) :=
    sumR_congr_h4 (fun a0 ha0 => by rw [hfa a0 ha0])
  rw [hrew2]
  apply sumR_bijection_h4 (p - 1) (fun a0 => ((a0 + 1) * a) % p - 1) (fun a1 => ((a1 + 1) * inv) % p - 1)
    (fun k => SAHierarchyExact.sumR p (fun b'' => y (affMap p (k + 1) b'' S)))
  · intro i hi
    have hpos := hnz (i + 1) (by omega) (by omega) a ha1 hap ⟨inv, hainv⟩
    have hlt : ((i + 1) * a) % p < p := Nat.mod_lt _ (by omega)
    refine ⟨by omega, ?_⟩
    have e1 : (((i + 1) * a) % p - 1) + 1 = ((i + 1) * a) % p := by omega
    have h1 : (((i + 1) * a) % p * inv) % p = i + 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (i + 1), hainv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e1, h1]; omega
  · intro j hj
    have hinv_a : (inv * a) % p = 1 := by rw [Nat.mul_comm]; exact hainv
    have hpos := hnz (j + 1) (by omega) (by omega) inv hinv1 hinvp ⟨a, hinv_a⟩
    have hlt : ((j + 1) * inv) % p < p := Nat.mod_lt _ (by omega)
    refine ⟨by omega, ?_⟩
    have e1 : (((j + 1) * inv) % p - 1) + 1 = ((j + 1) * inv) % p := by omega
    have h1 : (((j + 1) * inv) % p * a) % p = j + 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (j + 1), hinv_a, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e1, h1]; omega

private theorem hasCyclic4AP_affMap {p a b : Nat} (hp : 2 ≤ p) (hinv : hasModInvs4 p = true)
    (ha1 : 1 ≤ a) (hap : a < p) {S : List Nat}
    (h4 : hasCyclic4AP p S = true) : hasCyclic4AP p (affMap p a b S) = true := by
  obtain ⟨inv, _, _, hainv⟩ := exists_mod_inv_h4 hp hinv ha1 hap
  unfold hasCyclic4AP at h4 ⊢
  rw [List.any_eq_true] at h4; obtain ⟨x, hx, h4⟩ := h4
  rw [List.any_eq_true] at h4; obtain ⟨d0, hd0, h4⟩ := h4
  rw [List.mem_range] at hx hd0
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h4
  obtain ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩ := h4
  let x' := (a * x + b) % p
  let d' := (a * (d0 + 1)) % p
  have hd'_pos : 1 ≤ d' := by
    by_cases hz : d' = 0
    · exfalso
      have h1 : (inv * (a * (d0 + 1))) % p = (d0 + 1) % p := by
        rw [← Nat.mul_assoc, Nat.mul_comm inv a, Nat.mul_mod (a * inv), hainv, Nat.one_mul, Nat.mod_mod]
      have h2 : (inv * (a * (d0 + 1))) % p = (inv * d') % p :=
        (show (inv * d') % p = (inv * (a * (d0 + 1))) % p by dsimp only [d']; rw [Nat.mul_mod inv, Nat.mod_mod, ← Nat.mul_mod]).symm
      rw [hz, Nat.mul_zero, Nat.zero_mod] at h2
      rw [h2, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · omega
  have hd'_lt : d' < p := Nat.mod_lt _ (by omega)
  have hmem_aff : ∀ u ∈ S, (a * u + b) % p ∈ affMap p a b S := by
    intro u hu; unfold affMap; rw [mem_sortDedup_h4]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  have hstep : ∀ k : Nat, (x' + k * d') % p = (a * ((x + k * (d0 + 1)) % p) + b) % p := by
    intro k
    have eL : (x' + k * d') % p = (a * x + b + k * (a * (d0 + 1))) % p := by
      dsimp only [x', d']
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod k, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have eR : (a * ((x + k * (d0 + 1)) % p) + b) % p = (a * (x + k * (d0 + 1)) + b) % p := by
      rw [Nat.add_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [eL, eR]; congr 1
    have hcomm : k * (a * (d0 + 1)) = a * (k * (d0 + 1)) := by ac_rfl
    rw [Nat.mul_add a x (k * (d0 + 1)), hcomm]; omega
  rw [List.any_eq_true]; refine ⟨x', List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  rw [List.any_eq_true]; refine ⟨d' - 1, List.mem_range.mpr (by omega), ?_⟩
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  have hd_eq : d' - 1 + 1 = d' := by omega
  rw [hd_eq]
  refine ⟨⟨⟨hmem_aff x m0, ?_⟩, ?_⟩, ?_⟩
  · have h1 := hstep 1; simp only [Nat.one_mul] at h1; rw [h1]; exact hmem_aff _ m1
  · rw [hstep 2]; exact hmem_aff _ m2
  · rw [hstep 3]; exact hmem_aff _ m3

private theorem ybar_zero_4ap {p D : Nat} (hp : 2 ≤ p) (hinv : hasModInvs4 p = true)
    {y : List Nat → Int} (hy : CyclicSA3H4Feasible p D y) {S : List Nat}
    (h4 : hasCyclic4AP p S = true) : ybar p y S = 0 := by
  unfold ybar
  have hz : ∀ n, SAHierarchyExact.sumR n (fun _ => (0 : Int)) = 0 := by
    intro n; induction n with | zero => rfl | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; rfl
  have hin : ∀ a0, a0 < p - 1 → SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b S)) = 0 := by
    intro a0 ha0
    have heq : SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b S)) = SAHierarchyExact.sumR p (fun _ => 0) := by
      apply sumR_congr_h4; intro b _
      apply hy.zero_4ap
      · intro u hu; unfold affMap at hu; rw [mem_sortDedup_h4, List.mem_map] at hu
        obtain ⟨_, _, rfl⟩ := hu; exact Nat.mod_lt _ (by omega)
      · exact hasCyclic4AP_affMap hp hinv (by omega) (by omega) h4
    rw [heq, hz]
  rw [sumR_congr_h4 hin, hz]

private theorem ybar_nonneg_h4 {p D : Nat} (hp : 2 ≤ p) {y : List Nat → Int} (hy : CyclicSA3H4Feasible p D y)
    {S : List Nat} (hlen : S.length ≤ 4) : 0 ≤ ybar p y S := by
  unfold ybar
  apply sumR_nonneg_h4; intro a0 _
  apply sumR_nonneg_h4; intro b _
  apply hy.nonneg_set
  · intro u hu; unfold affMap at hu; rw [mem_sortDedup_h4, List.mem_map] at hu
    obtain ⟨_, _, rfl⟩ := hu; exact Nat.mod_lt _ (by omega)
  · unfold affMap; have := length_sortDedup_le_h4 (S.map (fun x => ((a0 + 1) * x + b) % p)); simp at this; omega

def evalCycTemplate4 (y : List Nat → Int) (tpl : CycTemplate) : Int :=
  (tpl.w : Int) * (cycSubsets tpl.J).foldl (fun acc T =>
    let sgn : Int := if T.length % 2 == 1 then -1 else 1
    let base := sortDedup (tpl.I ++ T)
    let term := 3 * y base
      - y (sortDedup (0 :: base))
      - y (sortDedup (1 :: base))
      - y (sortDedup (2 :: base))
      - y (sortDedup (3 :: base))
    acc + sgn * term) 0

def evalCycTemplates4 (y : List Nat → Int) : List CycTemplate → Int
  | [] => 0
  | t :: ts => evalCycTemplate4 y t + evalCycTemplates4 y ts

private theorem ybar_evalCycTemplate4_nonneg {p D : Nat} (hp : 4 ≤ p)
    {y : List Nat → Int} (hy : CyclicSA3H4Feasible p D y) (tpl : CycTemplate)
    (hlen : tpl.I.length + tpl.J.length ≤ 3) :
    0 ≤ evalCycTemplate4 (ybar p y) tpl := by
  unfold evalCycTemplate4
  apply Int.mul_nonneg (Int.natCast_nonneg tpl.w)
  have hswap_fold : ∀ (L : List (List Nat)) (g : List Nat → Nat → Nat → Int),
      L.foldl (fun acc T => acc + SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => g T a0 b))) 0 =
      SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => L.foldl (fun acc T => acc + g T a0 b) 0)) := by
    intro L g; induction L with
    | nil =>
      have hz : ∀ n, SAHierarchyExact.sumR n (fun _ => (0 : Int)) = 0 := by
        intro n; induction n with | zero => rfl | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; rfl
      simp [hz]
    | cons h t ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_init_h4, ih, ← sumR_add_h4]
      apply sumR_congr_h4; intro a0 _; rw [← sumR_add_h4]
      apply sumR_congr_h4; intro b _; rw [foldl_add_init_h4 t (g h a0 b)]
  let g (T : List Nat) (a0 b : Nat) : Int :=
    let a := a0 + 1
    let sgn : Int := if T.length % 2 == 1 then -1 else 1
    let base := sortDedup (tpl.I ++ T)
    let fS (S : List Nat) := y (affMap p a b S)
    sgn * (3 * fS base - fS (sortDedup (0 :: base)) - fS (sortDedup (1 :: base)) - fS (sortDedup (2 :: base)) - fS (sortDedup (3 :: base)))
  have hterm_eq : ∀ T,
      (if T.length % 2 == 1 then (-1 : Int) else 1) *
        (3 * ybar p y (sortDedup (tpl.I ++ T))
         - ybar p y (sortDedup (0 :: sortDedup (tpl.I ++ T)))
         - ybar p y (sortDedup (1 :: sortDedup (tpl.I ++ T)))
         - ybar p y (sortDedup (2 :: sortDedup (tpl.I ++ T)))
         - ybar p y (sortDedup (3 :: sortDedup (tpl.I ++ T)))) =
      SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => g T a0 b)) := by
    intro T; dsimp only [g]; unfold ybar
    have hlin : ∀ (n : Nat) (c : Int) (f0 f1 f2 f3 f4 : Nat → Int),
        c * (3 * SAHierarchyExact.sumR n f0 - SAHierarchyExact.sumR n f1 - SAHierarchyExact.sumR n f2 - SAHierarchyExact.sumR n f3 - SAHierarchyExact.sumR n f4) =
        SAHierarchyExact.sumR n (fun i => c * (3 * f0 i - f1 i - f2 i - f3 i - f4 i)) := by
      intro n c f0 f1 f2 f3 f4; induction n with
      | zero => simp [SAHierarchyExact.sumR]
      | succ m ih => unfold SAHierarchyExact.sumR; rw [← ih]; simp only [Int.mul_add, Int.mul_sub]; omega
    rw [hlin (p - 1)]; apply sumR_congr_h4; intro a0 _; rw [hlin p]
  have hrew : (cycSubsets tpl.J).foldl (fun acc T =>
        let sgn : Int := if T.length % 2 == 1 then -1 else 1
        let base := sortDedup (tpl.I ++ T)
        let term := 3 * ybar p y base
          - ybar p y (sortDedup (0 :: base)) - ybar p y (sortDedup (1 :: base))
          - ybar p y (sortDedup (2 :: base)) - ybar p y (sortDedup (3 :: base))
        acc + sgn * term) 0 =
      (cycSubsets tpl.J).foldl (fun acc T => acc + SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => g T a0 b))) 0 := by
    congr 1; funext acc T; dsimp only; rw [hterm_eq T]
  rw [hrew, hswap_fold]
  apply sumR_nonneg_h4; intro a0 ha0
  apply sumR_nonneg_h4; intro b hb
  let a := a0 + 1
  let mapEl (x : Nat) : Nat := (a * x + b) % p
  let I' := tpl.I.map mapEl
  let J' := tpl.J.map mapEl
  have hI' : ∀ x ∈ I', x < p := by intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ (by omega)
  have hJ' : ∀ x ∈ J', x < p := by intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ (by omega)
  have hlen' : I'.length + J'.length ≤ 3 := by simp [I', J']; exact hlen
  have hpos_ab := hy.lifted_4ap a b I' J' (by omega) (by omega) hb hI' hJ' hlen'
  have hsub_map : ∀ L : List Nat, cycSubsets (L.map mapEl) = (cycSubsets L).map (List.map mapEl) := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, cycSubsets, ih, List.map_append, List.map_map]; congr 1
  have hfold_map : ∀ (L : List (List Nat)) (f : List Nat → Int),
      (L.map (List.map mapEl)).foldl (fun acc T => acc + f T) 0 =
      L.foldl (fun acc T => acc + f (List.map mapEl T)) 0 := by
    intro L f; induction L with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons, List.foldl_cons, Int.zero_add]; rw [foldl_add_init_h4, foldl_add_init_h4 t (f (List.map mapEl h)), ih]
  rw [hsub_map, hfold_map] at hpos_ab
  have hcongr_g : ∀ T,
      g T a0 b =
      (if (List.map mapEl T).length % 2 == 1 then (-1 : Int) else 1) *
        (3 * y (sortDedup (I' ++ List.map mapEl T))
         - y (sortDedup (b :: sortDedup (I' ++ List.map mapEl T)))
         - y (sortDedup (((a + b) % p) :: sortDedup (I' ++ List.map mapEl T)))
         - y (sortDedup (((2 * a + b) % p) :: sortDedup (I' ++ List.map mapEl T)))
         - y (sortDedup (((3 * a + b) % p) :: sortDedup (I' ++ List.map mapEl T)))) := by
    intro T; dsimp only [g]; rw [List.length_map]
    have hbase : affMap p a b (sortDedup (tpl.I ++ T)) = sortDedup (I' ++ List.map mapEl T) := by
      unfold affMap; apply sortDedup_eq_h4; intro u
      simp only [List.mem_map, mem_sortDedup_h4, List.mem_append, I', mapEl]
      constructor
      · rintro ⟨x, hx | hx, rfl⟩; exact Or.inl ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩); exact ⟨x, Or.inl hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩
    have hadd : ∀ c : Nat,
        affMap p a b (sortDedup (c :: sortDedup (tpl.I ++ T))) =
        sortDedup (((a * c + b) % p) :: sortDedup (I' ++ List.map mapEl T)) := by
      intro c; unfold affMap; apply sortDedup_eq_h4; intro u
      simp only [List.mem_map, mem_sortDedup_h4, List.mem_cons, List.mem_append, I', mapEl]
      constructor
      · rintro ⟨x, rfl | hx | hx, rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl ⟨x, hx, rfl⟩); exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
      · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩); exact ⟨c, Or.inl rfl, rfl⟩; exact ⟨x, Or.inr (Or.inl hx), rfl⟩; exact ⟨x, Or.inr (Or.inr hx), rfl⟩
    have h0 : (a * 0 + b) % p = b := by simp [Nat.mod_eq_of_lt hb]
    have h1 : (a * 1 + b) % p = (a + b) % p := by simp
    have h2 : (a * 2 + b) % p = (2 * a + b) % p := by rw [Nat.mul_comm a 2]
    have h3 : (a * 3 + b) % p = (3 * a + b) % p := by rw [Nat.mul_comm a 3]
    rw [hbase, hadd 0, hadd 1, hadd 2, hadd 3, h0, h1, h2, h3]
  have heq_f : (cycSubsets tpl.J).foldl (fun acc T => acc + g T a0 b) 0 =
      (cycSubsets tpl.J).foldl (fun acc T =>
        let sgn : Int := if (List.map mapEl T).length % 2 == 1 then -1 else 1
        let base := sortDedup (I' ++ List.map mapEl T)
        let term := 3 * y base
          - y (sortDedup (b :: base)) - y (sortDedup (((a + b) % p) :: base))
          - y (sortDedup (((2 * a + b) % p) :: base)) - y (sortDedup (((3 * a + b) % p) :: base))
        acc + sgn * term) 0 := by
    congr 1; funext acc T; dsimp only; rw [hcongr_g T]
  rw [heq_f]; exact hpos_ab

def expandCycOne4 (tpl : CycTemplate) : List (List Nat × Int) :=
  (cycSubsets tpl.J).flatMap (fun T =>
    let sgn : Int := if T.length % 2 == 1 then -1 else 1
    let c : Int := (tpl.w : Int) * sgn
    let base := sortDedup (tpl.I ++ T)
    [(base, 3 * c), (sortDedup (0 :: base), -c), (sortDedup (1 :: base), -c), (sortDedup (2 :: base), -c), (sortDedup (3 :: base), -c)])

def expandCycTemplates4 : List CycTemplate → List (List Nat × Int)
  | [] => []
  | t :: ts => expandCycOne4 t ++ expandCycTemplates4 ts

def aggCyc4 (p : Nat) : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], acc => acc
  | (S, c) :: rest, acc =>
    if hasCyclic4AP p S then aggCyc4 p rest acc
    else aggCyc4 p rest (aggAdd (aglRep p S) c acc)

private theorem evalCycTerms_append_h4 (f : List Nat → Int) (L1 L2 : List (List Nat × Int)) :
    evalCycTerms f (L1 ++ L2) = evalCycTerms f L1 + evalCycTerms f L2 := by
  induction L1 with
  | nil => simp [evalCycTerms]
  | cons h t ih => rcases h with ⟨S, c⟩; simp only [List.cons_append, evalCycTerms, ih]; omega

private theorem evalCycTemplates4_eq_expand (f : List Nat → Int) (ts : List CycTemplate) :
    evalCycTemplates4 f ts = evalCycTerms f (expandCycTemplates4 ts) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [evalCycTemplates4, expandCycTemplates4, evalCycTerms_append_h4, ih]; congr 1
    unfold evalCycTemplate4 expandCycOne4
    have haux : ∀ (L : List (List Nat)) (g : List Nat → Int),
        (t.w : Int) * L.foldl (fun acc T => acc + g T) 0 = L.foldl (fun acc T => acc + (t.w : Int) * g T) 0 := by
      intro L g; induction L with
      | nil => simp
      | cons h r ihr => simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_init_h4, foldl_add_init_h4 r ((t.w : Int) * g h), Int.mul_add, ihr]
    rw [haux]
    have hflat : ∀ (L : List (List Nat)),
        L.foldl (fun acc T =>
          let sgn : Int := if T.length % 2 == 1 then -1 else 1
          let base := sortDedup (t.I ++ T)
          acc + (t.w : Int) * (sgn * (3 * f base - f (sortDedup (0 :: base)) - f (sortDedup (1 :: base)) - f (sortDedup (2 :: base)) - f (sortDedup (3 :: base))))) 0 =
        evalCycTerms f (L.flatMap (fun T =>
          let sgn : Int := if T.length % 2 == 1 then -1 else 1
          let c : Int := (t.w : Int) * sgn
          let base := sortDedup (t.I ++ T)
          [(base, 3 * c), (sortDedup (0 :: base), -c), (sortDedup (1 :: base), -c), (sortDedup (2 :: base), -c), (sortDedup (3 :: base), -c)])) := by
      intro L; induction L with
      | nil => rfl
      | cons h r ihr =>
        simp only [List.foldl_cons, List.flatMap_cons, Int.zero_add, evalCycTerms_append_h4]
        rw [foldl_add_init_h4, ihr]
        simp only [evalCycTerms, Int.add_zero, Int.mul_sub, Int.neg_mul, Int.mul_assoc]
        have h3 : (t.w : Int) * ((if h.length % 2 == 1 then (-1 : Int) else 1) * (3 * f (sortDedup (t.I ++ h)))) =
            3 * ((t.w : Int) * ((if h.length % 2 == 1 then (-1 : Int) else 1) * f (sortDedup (t.I ++ h)))) := by ac_rfl
        rw [h3]; omega
    exact hflat (cycSubsets t.J)

private theorem evalCycTerms_aggAdd_h4 (f : List Nat → Int) (S : List Nat) (c : Int) (acc : List (List Nat × Int)) :
    evalCycTerms f (aggAdd S c acc) = c * f S + evalCycTerms f acc := by
  induction acc with
  | nil => simp [aggAdd, evalCycTerms]
  | cons h t ih =>
    rcases h with ⟨S', c'⟩; unfold aggAdd
    by_cases heq : S == S'
    · have hs : S = S' := beq_iff_eq.mp heq
      subst hs; simp only [beq_self_eq_true, ite_true, evalCycTerms, Int.add_mul]; omega
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ite_false, evalCycTerms, ih]; omega

private theorem aglWitness_bounds_h4 (p : Nat) (hp : 2 ≤ p) (S : List Nat) :
    1 ≤ (aglWitness p S).1 ∧ (aglWitness p S).1 < p ∧ (aglWitness p S).2 < p := by
  have hmodInv : ∀ x, 1 ≤ modInvFast p x ∧ modInvFast p x < p := by
    intro x; unfold modInvFast
    have hgo : ∀ k, k < p → 1 ≤ modInvFast.go p x k ∧ modInvFast.go p x k < p := by
      intro k; induction k with
      | zero => intro _; unfold modInvFast.go; omega
      | succ m ih =>
        intro hm; unfold modInvFast.go
        split
        · omega
        · exact ih (by omega)
    exact hgo (p - 1) (by omega)
  unfold aglWitness
  cases S with
  | nil => dsimp; omega
  | cons x xs =>
    cases xs with
    | nil => dsimp; exact ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
    | cons y ys =>
      dsimp only
      have hfold : ∀ (L : List (Nat × Nat)) (init : (Nat × Nat) × List Nat),
          (1 ≤ init.1.1 ∧ init.1.1 < p ∧ init.1.2 < p) →
          (∀ ab ∈ L, 1 ≤ ab.1 ∧ ab.1 < p ∧ ab.2 < p) →
          let res := L.foldl (fun (acc : (Nat × Nat) × List Nat) (ab : Nat × Nat) =>
            let img := affMap p ab.1 ab.2 (x :: y :: ys)
            if lexLt img acc.2 then (ab, img) else acc) init
          1 ≤ res.1.1 ∧ res.1.1 < p ∧ res.1.2 < p := by
        intro L; induction L with
        | nil => intro init hinit _; exact hinit
        | cons ab rest ih =>
          intro init hinit hL; simp only [List.foldl_cons]; apply ih
          · split
            · exact hL ab (List.Mem.head _)
            · exact hinit
          · intro z hz; exact hL z (List.Mem.tail _ hz)
      apply hfold
      · dsimp; omega
      · intro ab hab
        rw [List.mem_flatMap] at hab; obtain ⟨u, _, hab⟩ := hab
        rw [List.mem_filterMap] at hab; obtain ⟨v, _, hopt⟩ := hab
        by_cases huv : (u == v) = true
        · simp [huv] at hopt
        · simp only [Bool.eq_false_iff.mpr huv, Bool.false_eq_true, ite_false, Option.some.injEq] at hopt
          subst hopt; dsimp only; have hm := hmodInv ((v + p - u % p) % p)
          exact ⟨hm.1, hm.2, Nat.mod_lt _ (by omega)⟩

private theorem evalCycTerms_aggCyc4 {p D : Nat} (hp : 2 ≤ p) (hinv : hasModInvs4 p = true)
    {y : List Nat → Int} (hy : CyclicSA3H4Feasible p D y) (L acc : List (List Nat × Int)) :
    evalCycTerms (ybar p y) (aggCyc4 p L acc) = evalCycTerms (ybar p y) L + evalCycTerms (ybar p y) acc := by
  induction L generalizing acc with
  | nil => simp [aggCyc4, evalCycTerms]
  | cons sc rest ih =>
    rcases sc with ⟨S, c⟩; unfold aggCyc4
    by_cases h4 : hasCyclic4AP p S = true
    · rw [ite_eq_left h4, ih acc]
      simp only [evalCycTerms, ybar_zero_4ap hp hinv hy h4, Int.mul_zero, Int.zero_add]
    · rw [ite_eq_right h4, ih (aggAdd (aglRep p S) c acc), evalCycTerms_aggAdd_h4]
      have hrep : ybar p y (aglRep p S) = ybar p y S := by
        unfold aglRep; have hb := aglWitness_bounds_h4 p hp S
        exact ybar_affMap_eq_h4 hp hinv y hb.1 hb.2.1 hb.2.2 S
      simp only [evalCycTerms, hrep]; omega

private theorem evalCycTerms_checkCycAgg_le_h4 {p D : Nat} (hp : 2 ≤ p)
    {y : List Nat → Int} (hy : CyclicSA3H4Feasible p D y) (c0 c1 : Int) (L : List (List Nat × Int))
    (hchk : checkCycAgg c0 c1 L = true) :
    evalCycTerms (ybar p y) L ≤ c0 * ybar p y [] + c1 * ybar p y [0] := by
  have haux : ∀ (M : List (List Nat × Int)),
      M.all (fun sc => if sc.1 == [] then sc.2 == c0 else if sc.1 == [0] then sc.2 == c1 else sc.1.length ≤ 4 && sc.2 ≤ 0) = true →
      evalCycTerms (ybar p y) M ≤
        ((M.foldl (fun n sc => if sc.1 == [] then n + 1 else n) 0 : Nat) : Int) * (c0 * ybar p y []) +
        ((M.foldl (fun n sc => if sc.1 == [0] then n + 1 else n) 0 : Nat) : Int) * (c1 * ybar p y [0]) := by
    intro M; induction M with
    | nil => intro _; simp [evalCycTerms]
    | cons sc rest ih =>
      intro hall; rcases sc with ⟨S, c⟩
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have ih' := ih hall.2
      have hcnt : ∀ (P : List Nat × Int → Bool) (init : Nat) (R : List (List Nat × Int)),
          R.foldl (fun n x => if P x then n + 1 else n) init = init + R.foldl (fun n x => if P x then n + 1 else n) 0 := by
        intro P init R; induction R generalizing init with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.foldl_cons]
          by_cases hp' : P x = true
          · rw [ite_eq_left hp', ite_eq_left hp', ihx (init + 1), ihx 1]; omega
          · rw [ite_eq_right hp', ite_eq_right hp', ihx init]
      simp only [evalCycTerms, List.foldl_cons]
      have h1 := hall.1
      by_cases hS0 : S = []
      · subst hS0; simp only [beq_self_eq_true, ite_true] at h1 ⊢
        have hc : c = c0 := beq_iff_eq.mp h1; subst hc
        have h01 : (0 + 1 : Nat) = 1 := rfl
        rw [h01, hcnt (fun sc => sc.1 == []) 1 rest]
        have hneq : ([] == [0]) = false := rfl; rw [hneq]; simp only [Bool.false_eq_true, ite_false]
        have : ((1 + List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == []) = true then n + 1 else n) 0 rest : Nat) : Int) =
            1 + ((List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == []) = true then n + 1 else n) 0 rest : Nat) : Int) := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega
      · have hbeq0 : (S == []) = false := beq_false_of_ne hS0
        simp only [hbeq0, Bool.false_eq_true, ite_false] at h1 ⊢
        by_cases hS1 : S = [0]
        · subst hS1; simp only [beq_self_eq_true, ite_true] at h1 ⊢
          have hc : c = c1 := beq_iff_eq.mp h1; subst hc
          have h01 : (0 + 1 : Nat) = 1 := rfl
          rw [h01, hcnt (fun sc => sc.1 == [0]) 1 rest]
          have : ((1 + List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == [0]) = true then n + 1 else n) 0 rest : Nat) : Int) =
              1 + ((List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == [0]) = true then n + 1 else n) 0 rest : Nat) : Int) := by omega
          rw [this, Int.add_mul, Int.one_mul]; omega
        · have hbeq1 : (S == [0]) = false := beq_false_of_ne hS1
          simp only [hbeq1, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
          have hnn := ybar_nonneg_h4 hp hy h1.1
          have hle0 : c * ybar p y S ≤ 0 := by have := Int.mul_nonneg (show 0 ≤ -c by omega) hnn; rw [Int.neg_mul] at this; omega
          omega
  unfold checkCycAgg at hchk
  cases L with
  | nil => cases hchk
  | cons h t =>
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨_, _⟩, hrest⟩, hc0⟩, hc1⟩ := hchk
    have hc0' : (h :: t).foldl (fun n sc => if sc.1 == [] then n + 1 else n) 0 = 1 := beq_iff_eq.mp hc0
    have hc1' : (h :: t).foldl (fun n sc => if sc.1 == [0] then n + 1 else n) 0 = 1 := beq_iff_eq.mp hc1
    have hle := haux (h :: t) hrest; rw [hc0', hc1'] at hle
    simp only [Int.ofNat_one, Int.one_mul] at hle; exact hle

private theorem cyclic_sa3_h4_certified_upper (p num den c0 c1neg g : Nat) (hp : 4 ≤ p)
    (hinv : hasModInvs4 p = true) (hg : 0 < g)
    (hc0 : c0 = num * g) (hc1 : c1neg = den * g)
    (ts : List CycTemplate)
    (hval : validCycTemplates p ts = true)
    (hchk : checkCycAgg (c0 : Int) (-(c1neg : Int)) (aggCyc4 p (expandCycTemplates4 ts) []) = true)
    {D : Nat} {y : List Nat → Int} (hy : CyclicSA3H4Feasible p D y) :
    (den : Int) * SAHierarchyExact.sumR p (fun i => y [i]) ≤ (num : Int) * (p : Int) * (D : Int) := by
  have hts_nn : 0 ≤ evalCycTemplates4 (ybar p y) ts := by
    unfold validCycTemplates at hval; clear hchk
    induction ts with
    | nil => exact Int.le_refl 0
    | cons t rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨_, _⟩, hlen⟩, hrest⟩ := hval
      have h1 := ybar_evalCycTemplate4_nonneg hp hy t hlen
      have h2 := ih hrest; unfold evalCycTemplates4; omega
  have heq_exp : evalCycTemplates4 (ybar p y) ts = evalCycTerms (ybar p y) (aggCyc4 p (expandCycTemplates4 ts) []) := by
    rw [evalCycTemplates4_eq_expand, evalCycTerms_aggCyc4 (by omega) hinv hy]; simp [evalCycTerms]
  have hle := evalCycTerms_checkCycAgg_le_h4 (by omega) hy (c0 : Int) (-(c1neg : Int)) _ hchk
  rw [← heq_exp] at hle
  have h0_le : 0 ≤ (c0 : Int) * ybar p y [] + (-(c1neg : Int)) * ybar p y [0] := Int.le_trans hts_nn hle
  rw [ybar_empty_h4 p D y hy.empty_eq, ybar_singleton_h4 p y] at h0_le
  have hmain : (c1neg : Int) * (((p - 1 : Nat) : Int) * SAHierarchyExact.sumR p (fun i => y [i])) ≤
      (c0 : Int) * (((p - 1 : Nat) : Int) * (p : Int) * (D : Int)) := by
    rw [Int.neg_mul] at h0_le; omega
  have hscale : 0 < (g : Int) * ((p - 1 : Nat) : Int) := Int.mul_pos (by omega) (by omega)
  apply scale_div_le_h4 hscale
  have hL : (g : Int) * ((p - 1 : Nat) : Int) * ((den : Int) * SAHierarchyExact.sumR p (fun i => y [i])) =
      (c1neg : Int) * (((p - 1 : Nat) : Int) * SAHierarchyExact.sumR p (fun i => y [i])) := by
    have : (c1neg : Int) = (den : Int) * (g : Int) := by rw [hc1]; simp
    rw [this]; ac_rfl
  have hR : (g : Int) * ((p - 1 : Nat) : Int) * ((num : Int) * (p : Int) * (D : Int)) =
      (c0 : Int) * (((p - 1 : Nat) : Int) * (p : Int) * (D : Int)) := by
    have : (c0 : Int) = (num : Int) * (g : Int) := by rw [hc0]; simp
    rw [this]; ac_rfl
  rw [hL, hR]; exact hmain

/-! ### Section 4. Certified Duals for `p ∈ {7, 11, 13, 17}` & Headline Phase-Transition Theorem -/

def cycH4Dual_7 : List CycTemplate := [
  { w := 8, I := [], J := [0, 4] },
  { w := 3, I := [1], J := [4] },
  { w := 27, I := [0, 2], J := [6] },
  { w := 12, I := [1], J := [5, 6] }
]
def cycH4Dual_11 : List CycTemplate := [
  { w := 4, I := [], J := [4, 10] },
  { w := 17, I := [0, 1], J := [10] },
  { w := 9, I := [0], J := [4, 7] },
  { w := 1, I := [0, 5], J := [8] }
]
def cycH4Dual_13 : List CycTemplate := [
  { w := 116, I := [0, 2], J := [8] },
  { w := 247, I := [0, 2], J := [12] },
  { w := 29, I := [0, 3], J := [4] },
  { w := 175, I := [0, 3], J := [5] },
  { w := 3, I := [0], J := [6, 8] },
  { w := 101, I := [0], J := [6, 12] },
  { w := 233, I := [0], J := [7, 9] },
  { w := 37, I := [0], J := [10, 11] },
  { w := 58, I := [1], J := [6, 12] },
  { w := 58, I := [], J := [5, 6, 8] },
  { w := 59, I := [], J := [5, 7, 9] }
]
def cycH4Dual_17 : List CycTemplate := [
  { w := 22, I := [0, 1], J := [5] },
  { w := 66, I := [0, 1], J := [16] },
  { w := 38, I := [0, 2], J := [10] },
  { w := 16, I := [0], J := [6, 7] },
  { w := 40, I := [0], J := [7, 14] },
  { w := 24, I := [0], J := [9, 13] },
  { w := 16, I := [1], J := [6, 16] },
  { w := 16, I := [], J := [4, 6, 16] },
  { w := 9, I := [], J := [4, 10, 16] },
  { w := 1, I := [], J := [6, 10, 14] }
]

private theorem hinv4_7 : hasModInvs4 7 = true := by decide
private theorem hval4_7 : validCycTemplates 7 cycH4Dual_7 = true := by decide
private theorem hchk4_7 : checkCycAgg (24) (-42) (aggCyc4 7 (expandCycTemplates4 cycH4Dual_7) []) = true := by decide

private theorem hinv4_11 : hasModInvs4 11 = true := by decide
private theorem hval4_11 : validCycTemplates 11 cycH4Dual_11 = true := by decide
private theorem hchk4_11 : checkCycAgg (12) (-22) (aggCyc4 11 (expandCycTemplates4 cycH4Dual_11) []) = true := by decide

private theorem hinv4_13 : hasModInvs4 13 = true := by decide
private theorem hval4_13 : validCycTemplates 13 cycH4Dual_13 = true := by decide
private theorem hchk4_13 : checkCycAgg (351) (-657) (aggCyc4 13 (expandCycTemplates4 cycH4Dual_13) []) = true := by decide

private theorem hinv4_17 : hasModInvs4 17 = true := by decide
private theorem hval4_17 : validCycTemplates 17 cycH4Dual_17 = true := by decide
private theorem hchk4_17 : checkCycAgg (78) (-146) (aggCyc4 17 (expandCycTemplates4 cycH4Dual_17) []) = true := by decide

/-- Concrete integral 4-AP-free indicator witnesses for `Z_7` (size 4) and `Z_11` (size 6). -/
def inA_Z7 (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 4
def inA_Z11 (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 4 || x == 5 || x == 7

private theorem hfree_Z7 : ∀ a d : Nat, a < 7 → 1 ≤ d → d < 7 →
    ¬ (inA_Z7 a = true ∧ inA_Z7 ((a + d) % 7) = true ∧ inA_Z7 ((a + 2 * d) % 7) = true ∧ inA_Z7 ((a + 3 * d) % 7) = true) := by
  have hdec : (List.range 7).all (fun a => (List.range 6).all (fun d0 =>
      let d := d0 + 1
      !(inA_Z7 a && inA_Z7 ((a + d) % 7) && inA_Z7 ((a + 2 * d) % 7) && inA_Z7 ((a + 3 * d) % 7)))) = true := by decide
  intro a d ha hd1 hd7 ⟨h0, h1, h2, h3⟩
  rw [List.all_eq_true] at hdec; have ha' := hdec a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at ha'; have hd' := ha' (d - 1) (List.mem_range.mpr (by omega))
  have hdeq : d - 1 + 1 = d := by omega
  simp only [hdeq, h0, h1, h2, h3, Bool.and_self, Bool.not_true] at hd'
  cases hd'

private theorem hfree_Z11 : ∀ a d : Nat, a < 11 → 1 ≤ d → d < 11 →
    ¬ (inA_Z11 a = true ∧ inA_Z11 ((a + d) % 11) = true ∧ inA_Z11 ((a + 2 * d) % 11) = true ∧ inA_Z11 ((a + 3 * d) % 11) = true) := by
  have hdec : (List.range 11).all (fun a => (List.range 10).all (fun d0 =>
      let d := d0 + 1
      !(inA_Z11 a && inA_Z11 ((a + d) % 11) && inA_Z11 ((a + 2 * d) % 11) && inA_Z11 ((a + 3 * d) % 11)))) = true := by decide
  intro a d ha hd1 hd11 ⟨h0, h1, h2, h3⟩
  rw [List.all_eq_true] at hdec; have ha' := hdec a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at ha'; have hd' := ha' (d - 1) (List.mem_range.mpr (by omega))
  have hdeq : d - 1 + 1 = d := by omega
  simp only [hdeq, h0, h1, h2, h3, Bool.and_self, Bool.not_true] at hd'
  cases hd'

/-- **THEOREM 3.5 (EXACT NON-SYMMETRIC ROUND-3 `H_4(Z/pZ)` INTEGRALITY-TO-ROOK PHASE TRANSITION)**:
    Without ANY symmetry assumption on `y`:
    1. **Integrally exact at `p = 7`**: `SA_3(H_4(Z_7)) = 4` (attained integrally by `{0, 1, 2, 4}` with `D = 1`,
       and `sumY1 <= 4 * D` for EVERY `CyclicSA3H4Feasible 7 D y`).
    2. **Integrally exact at `p = 11`**: `SA_3(H_4(Z_11)) = 6` (attained integrally by `{0, 1, 2, 4, 5, 7}` with `D = 1`,
       and `sumY1 <= 6 * D` for EVERY `CyclicSA3H4Feasible 11 D y`).
    3. **Exact Rook collapse at `p = 13` and `p = 17`**: `SA_3(H_4(Z_p)) / p = 39 / 73` (attained by `Rook(4, 3)`
       with `D = 73`, and `73 * sumY1 <= 39 * p * D` for EVERY `CyclicSA3H4Feasible p D y`).
    4. **Strict ordering**: `6/13 < 8/17 < 39/73 < 6/11 < 4/7`. -/
theorem cyclic_sa3_H4_integrality_to_rook_transition :
    (CyclicSA3H4Feasible 7 1 (cycIndicator inA_Z7) ∧
      SAHierarchyExact.sumR 7 (fun i => cycIndicator inA_Z7 [i]) = 4 ∧
      ∀ (D : Nat) (y : List Nat → Int), CyclicSA3H4Feasible 7 D y →
        SAHierarchyExact.sumR 7 (fun i => y [i]) ≤ 4 * (D : Int)) ∧
    (CyclicSA3H4Feasible 11 1 (cycIndicator inA_Z11) ∧
      SAHierarchyExact.sumR 11 (fun i => cycIndicator inA_Z11 [i]) = 6 ∧
      ∀ (D : Nat) (y : List Nat → Int), CyclicSA3H4Feasible 11 D y →
        SAHierarchyExact.sumR 11 (fun i => y [i]) ≤ 6 * (D : Int)) ∧
    (∀ p : Nat, p = 13 ∨ p = 17 →
      (CyclicSA3H4Feasible p 73 cycRook3H4 ∧
        SAHierarchyExact.sumR p (fun i => cycRook3H4 [i]) = 39 * (p : Int)) ∧
      (∀ (D : Nat) (y : List Nat → Int), CyclicSA3H4Feasible p D y →
        73 * SAHierarchyExact.sumR p (fun i => y [i]) ≤ 39 * (p : Int) * (D : Int))) ∧
    (6 * 17 < 8 * 13 ∧ 8 * 73 < 39 * 17 ∧ 39 * 11 < 6 * 73 ∧ 6 * 7 < 4 * 11) := by
  refine ⟨⟨cyclic_h4_indicator_feasible 7 inA_Z7 hfree_Z7, by decide, ?_⟩,
          ⟨cyclic_h4_indicator_feasible 11 inA_Z11 hfree_Z11, by decide, ?_⟩,
          ?_, by decide⟩
  · intro D y hy
    have h7 := cyclic_sa3_h4_certified_upper 7 4 7 24 42 6 (by decide) hinv4_7 (by decide) rfl rfl cycH4Dual_7 hval4_7 hchk4_7 hy
    omega
  · intro D y hy
    have h11 := cyclic_sa3_h4_certified_upper 11 6 11 12 22 2 (by decide) hinv4_11 (by decide) rfl rfl cycH4Dual_11 hval4_11 hchk4_11 hy
    omega
  · intro p hp
    rcases hp with rfl | rfl
    · exact ⟨cyclic_h4_rook3_feasible 13 (by decide) (by decide) (by decide),
        fun D y hy => cyclic_sa3_h4_certified_upper 13 39 73 351 657 9 (by decide) hinv4_13 (by decide) rfl rfl cycH4Dual_13 hval4_13 hchk4_13 hy⟩
    · exact ⟨cyclic_h4_rook3_feasible 17 (by decide) (by decide) (by decide),
        fun D y hy => cyclic_sa3_h4_certified_upper 17 39 73 78 146 2 (by decide) hinv4_17 (by decide) rfl rfl cycH4Dual_17 hval4_17 hchk4_17 hy⟩

end CyclicSA3H4Transition
