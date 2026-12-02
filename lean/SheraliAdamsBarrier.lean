import SA2DualSoundness

/-!
# Strict Quantitative Improvement of the All-Round Sherali-Adams Barrier (`P5 Q7` & `P5 Q6`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice` (`[propext, Quot.sound]` only)
Lean 4.35.0 formalization constructing an explicit **2-moment exchangeable pseudo-distribution**
(`y_S = 0` for `|S| ≥ 3`) for every fixed Sherali-Adams round `t ≥ 1` and every `k ≥ 3`:
* For `k = 3` and ALL `t ≥ 1` (`sa_t_k3_formula`, `beats_uniform_k3`):
  `SA_t(H_3(N)) ≥ (2(t + 1) / (t^2 + 3t + 3)) * N` (`4/7, 6/13, 8/21, 10/31, 12/43, ...`),
  which **strictly improves** upon the uniform `(k-1)`-subset barrier `2 / (t + 3)` of
  `SheraliAdamsHierarchyBarrier.lean` for EVERY `t ≥ 1` (margin `2t > 0`) and is exact at `t = 1` (`4/7`).
* For `t = 1` and ALL `k ≥ 3` (`sa1_general_k_lower`, `beats_uniform_round1`):
  `SA_1(H_k(N)) ≥ ((k - 1)^2 / (k^2 - k + 1)) * N` (`4/7, 9/13, 16/21, 25/31, 36/43, ...`),
  strictly improving `(k - 1) / (k + 1)` for EVERY `k ≥ 3`.
* Direct bridge to full round-2 `UFull` (`sa2_full_six_thirteenths`): independently proves
  `UFull(N) ≥ (6/13) * N` for all `N` via the `k = 3, t = 2` specialization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SheraliAdamsBarrier

open SA2DualSoundness

/-! ### 1. Finite-Set Representation & Exact Inclusion-Exclusion Helpers -/

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.elem x then dedup xs else x :: dedup xs

theorem mem_dedup : ∀ (l : List Nat) (z : Nat), z ∈ dedup l ↔ z ∈ l
  | [], z => by simp [dedup]
  | x :: xs, z => by
    unfold dedup
    cases h : xs.elem x with
    | true =>
      simp only [↓reduceIte, mem_dedup xs z]
      have hx : x ∈ xs := List.mem_of_elem_eq_true h
      constructor
      · intro hz; exact List.mem_cons_of_mem x hz
      · intro hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hx
        · exact hzs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedup xs z]

theorem dedup_nodup : ∀ l : List Nat, (dedup l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedup
    cases h : xs.elem x with
    | true => simp only [↓reduceIte]; exact dedup_nodup xs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : x ∉ dedup xs := by
        intro hm
        have hmem : x ∈ xs := (mem_dedup xs x).mp hm
        have ht := List.elem_eq_true_of_mem hmem
        rw [ht] at h; cases h
      exact List.nodup_cons.mpr ⟨hnot, dedup_nodup xs⟩

def atomSum (y : List Nat → Int) (A : List Nat) : List Nat → Int
  | [] => y A
  | b :: Bs => atomSum y A Bs - atomSum y (b :: A) Bs

def SetExtensional (y : List Nat → Int) : Prop :=
  ∀ S T : List Nat, (∀ z, z ∈ S ↔ z ∈ T) → y S = y T

theorem atomSum_ext {y : List Nat → Int} (hext : SetExtensional y)
    {A1 A2 : List Nat} (hA : ∀ z, z ∈ A1 ↔ z ∈ A2) :
    ∀ B : List Nat, atomSum y A1 B = atomSum y A2 B
  | [] => hext A1 A2 hA
  | b :: Bs => by
    simp only [atomSum]
    rw [atomSum_ext hext hA Bs]
    have hAb : ∀ z, z ∈ b :: A1 ↔ z ∈ b :: A2 := fun z => by
      simp only [List.mem_cons, hA z]
    rw [atomSum_ext hext hAb Bs]

theorem atomSum_mem_cancel {y : List Nat → Int} (hext : SetExtensional y)
    {v : Nat} : ∀ (A B : List Nat), v ∈ B → atomSum y (v :: A) B = 0
  | A, [], hv => by cases hv
  | A, b :: Bs, hv => by
    simp only [atomSum]
    rcases List.mem_cons.mp hv with rfl | hvs
    · have hsame : atomSum y (v :: v :: A) Bs = atomSum y (v :: A) Bs :=
        atomSum_ext hext (fun z => by
          simp only [List.mem_cons]
          exact ⟨fun h => h.elim Or.inl id, Or.inr⟩) Bs
      rw [hsame]
      omega
    · have h1 := atomSum_mem_cancel hext A Bs hvs
      have h2 : atomSum y (b :: v :: A) Bs = atomSum y (v :: b :: A) Bs :=
        atomSum_ext hext (fun z => by
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)) Bs
      rw [h1, h2, atomSum_mem_cancel hext (b :: A) Bs hvs]
      omega

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def liftAP (y : List Nat → Int) (k : Nat) (e A B : List Nat) : Int :=
  ((k - 1 : Nat) : Int) * atomSum y A B - sumList (e.map (fun v => atomSum y (v :: A) B))

def apList (a d : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => apList a d m ++ [a + m * d]

theorem apList_length (a d : Nat) : ∀ m, (apList a d m).length = m
  | 0 => rfl
  | m + 1 => by simp [apList, apList_length a d m]

theorem mem_apList {a d m x : Nat} :
    x ∈ apList a d m ↔ ∃ i, i < m ∧ x = a + i * d := by
  induction m with
  | zero => simp [apList]
  | succ m ih =>
    simp only [apList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨m, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i < m
      · left; exact ⟨i, h, rfl⟩
      · right
        have him : i = m := by omega
        rw [him]

theorem apList_nodup {a d : Nat} (hd : 0 < d) : ∀ m, (apList a d m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    simp only [apList]
    rw [List.nodup_append]
    refine ⟨apList_nodup hd m, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨i, hi, rfl⟩ := mem_apList.mp hx
    have hmul : i * d < m * d := Nat.mul_lt_mul_of_pos_right hi hd
    omega

/-- Full integer-scaled round-`t` Sherali-Adams LP feasibility on the `k`-AP hypergraph `H_k(N)`. -/
structure SATFeasible (k t N D : Nat) (y : List Nat → Int) : Prop where
  D_pos : 0 < D
  ext : SetExtensional y
  empty_eq : y [] = (D : Int)
  ap_zero : ∀ a d S, 0 < d → a + (k - 1) * d < N →
      (∀ x ∈ apList a d k, x ∈ S) → y S = 0
  atom_nonneg : ∀ A B : List Nat,
      A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) →
      (∀ x ∈ A, x < N) → (∀ x ∈ B, x < N) →
      A.length + B.length ≤ t + 1 →
      0 ≤ atomSum y A B
  lift_nonneg : ∀ a d, 0 < d → a + (k - 1) * d < N →
      ∀ A B : List Nat,
      A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) →
      (∀ x ∈ A, x < N) → (∀ x ∈ B, x < N) →
      A.length + B.length ≤ t →
      0 ≤ liftAP y k (apList a d k) A B

def objSA (N : Nat) (y : List Nat → Int) : Int :=
  sumR N (fun i => y [i])

/-! ### 2. Exact Two-Moment Witness Family for Arbitrary `k ≥ 3` and `t ≥ 1` -/

def denomKT (k t : Nat) : Nat :=
  (k - 1) * (k - 2) * t * t + k * (k - 1) * t + 2 * k

def c1KT (k t : Nat) : Nat :=
  2 * (k - 1) * ((k - 2) * t + 1)

def c2KT (k : Nat) : Nat :=
  2 * (k - 1) * (k - 2)

def twoMoment (D c1 c2 : Nat) (S : List Nat) : Int :=
  match (dedup S).length with
  | 0 => (D : Int)
  | 1 => (c1 : Int)
  | 2 => (c2 : Int)
  | _ => 0

private theorem nodup_length_eq_of_iff {L1 L2 : List Nat} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (hiff : ∀ z, z ∈ L1 ↔ z ∈ L2) : L1.length = L2.length :=
  Nat.le_antisymm
    (h1.length_le_of_subset (fun z hz => (hiff z).mp hz))
    (h2.length_le_of_subset (fun z hz => (hiff z).mpr hz))

theorem twoMoment_ext (D c1 c2 : Nat) : SetExtensional (twoMoment D c1 c2) := by
  intro S T hST
  unfold twoMoment
  have hlen : (dedup S).length = (dedup T).length :=
    nodup_length_eq_of_iff (dedup_nodup S) (dedup_nodup T) (fun z => by
      rw [mem_dedup, mem_dedup]; exact hST z)
  rw [hlen]

theorem dedup_length_of_nodup {L : List Nat} (h : L.Nodup) : (dedup L).length = L.length :=
  nodup_length_eq_of_iff (dedup_nodup L) h (fun z => mem_dedup L z)

def atomFormula (D c1 c2 a b : Nat) : Int :=
  match a with
  | 0 => (D : Int) - (b : Int) * (c1 : Int) + ((b * (b - 1) / 2 : Nat) : Int) * (c2 : Int)
  | 1 => (c1 : Int) - (b : Int) * (c2 : Int)
  | 2 => (c2 : Int)
  | _ => 0

private theorem choose2_succ (b : Nat) :
    (b + 1) * b / 2 = b * (b - 1) / 2 + b := by
  cases b with
  | zero => rfl
  | succ m =>
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.add_mul, Nat.mul_succ, Nat.one_mul]; omega
    rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem atomFormula_step (D c1 c2 a b : Nat) :
    atomFormula D c1 c2 a (b + 1) = atomFormula D c1 c2 a b - atomFormula D c1 c2 (a + 1) b := by
  match a with
  | 0 =>
    simp only [atomFormula, Nat.add_sub_cancel, choose2_succ]
    have hmul1 : ((b + 1 : Nat) : Int) * (c1 : Int) = (b : Int) * (c1 : Int) + (c1 : Int) := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    have hmul2 : (((b * (b - 1) / 2 + b : Nat) : Int)) * (c2 : Int) =
        ((b * (b - 1) / 2 : Nat) : Int) * (c2 : Int) + (b : Int) * (c2 : Int) := by
      rw [Int.natCast_add, Int.add_mul]
    rw [hmul1, hmul2]
    omega
  | 1 =>
    simp only [atomFormula]
    have hmul : ((b + 1 : Nat) : Int) * (c2 : Int) = (b : Int) * (c2 : Int) + (c2 : Int) := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [hmul]
    omega
  | 2 =>
    simp only [atomFormula]; omega
  | _ + 3 =>
    simp only [atomFormula]; omega

theorem atomSum_twoMoment (D c1 c2 : Nat) :
    ∀ (B A : List Nat), A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) →
      atomSum (twoMoment D c1 c2) A B = atomFormula D c1 c2 A.length B.length
  | [], A, hA, _, _ => by
    simp only [atomSum, twoMoment, dedup_length_of_nodup hA, List.length_nil]
    cases A.length with
    | zero => simp [atomFormula]
    | succ n =>
      cases n with
      | zero => simp [atomFormula]
      | succ m =>
        cases m with
        | zero => simp [atomFormula]
        | succ _ => simp [atomFormula]
  | b :: Bs, A, hA, hB, hdisj => by
    rw [List.nodup_cons] at hB
    have hbA : b ∉ A := fun hm => hdisj b hm (List.mem_cons_self ..)
    have hA' : (b :: A).Nodup := List.nodup_cons.mpr ⟨hbA, hA⟩
    have hdisj1 : ∀ x ∈ A, x ∉ Bs := fun x hx hxs => hdisj x hx (List.mem_cons_of_mem b hxs)
    have hdisj2 : ∀ x ∈ b :: A, x ∉ Bs := by
      intro x hx hxs
      rcases List.mem_cons.mp hx with rfl | hxA
      · exact hB.1 hxs
      · exact hdisj1 x hxA hxs
    simp only [atomSum, List.length_cons]
    rw [atomSum_twoMoment D c1 c2 Bs A hA hB.2 hdisj1,
        atomSum_twoMoment D c1 c2 Bs (b :: A) hA' hB.2 hdisj2]
    simp only [List.length_cons]
    exact (atomFormula_step D c1 c2 A.length Bs.length).symm

/-! ### 3. Counting Edge Intersections & Exact Algebraic Positivity -/

private theorem sumList_map_edge (D c1 c2 : Nat) {A B : List Nat}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ x ∈ A, x ∉ B) :
    ∀ e : List Nat,
      sumList (e.map (fun v => atomSum (twoMoment D c1 c2) (v :: A) B)) =
        ((e.filter (fun v => A.elem v)).length : Int) * atomFormula D c1 c2 A.length B.length +
        ((e.filter (fun v => !(A.elem v) && !(B.elem v))).length : Int) *
          atomFormula D c1 c2 (A.length + 1) B.length
  | [] => by simp [sumList]
  | v :: vs => by
    simp only [List.map_cons, sumList, List.filter_cons]
    rw [sumList_map_edge D c1 c2 hA hB hdisj vs]
    by_cases hvA : v ∈ A
    · have heA : A.elem v = true := List.elem_eq_true_of_mem hvA
      have hterm : atomSum (twoMoment D c1 c2) (v :: A) B =
          atomFormula D c1 c2 A.length B.length := by
        rw [atomSum_ext (twoMoment_ext D c1 c2) (fun z => by
          simp only [List.mem_cons]
          exact ⟨fun h => h.elim (fun hz => hz ▸ hvA) id, Or.inr⟩) B]
        exact atomSum_twoMoment D c1 c2 B A hA hB hdisj
      rw [hterm]
      simp only [heA, Bool.not_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true,
        List.length_cons]
      have hmul : (((List.filter (fun v => A.elem v) vs).length + 1 : Nat) : Int) *
          atomFormula D c1 c2 A.length B.length =
          ((List.filter (fun v => A.elem v) vs).length : Int) * atomFormula D c1 c2 A.length B.length +
          atomFormula D c1 c2 A.length B.length := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      rw [hmul]; omega
    · have heA : A.elem v = false := by
        cases h : A.elem v
        · rfl
        · exact False.elim (hvA (List.mem_of_elem_eq_true h))
      by_cases hvB : v ∈ B
      · have heB : B.elem v = true := List.elem_eq_true_of_mem hvB
        have hterm : atomSum (twoMoment D c1 c2) (v :: A) B = 0 :=
          atomSum_mem_cancel (twoMoment_ext D c1 c2) A B hvB
        rw [hterm]
        simp only [heA, heB, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · have heB : B.elem v = false := by
          cases h : B.elem v
          · rfl
          · exact False.elim (hvB (List.mem_of_elem_eq_true h))
        have hA' : (v :: A).Nodup := List.nodup_cons.mpr ⟨hvA, hA⟩
        have hdisj' : ∀ x ∈ v :: A, x ∉ B := by
          intro x hx hxb
          rcases List.mem_cons.mp hx with rfl | hxA
          · exact hvB hxb
          · exact hdisj x hxA hxb
        have hterm : atomSum (twoMoment D c1 c2) (v :: A) B =
            atomFormula D c1 c2 (A.length + 1) B.length := by
          simpa [List.length_cons] using atomSum_twoMoment D c1 c2 B (v :: A) hA' hB hdisj'
        rw [hterm]
        simp only [heA, heB, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        have hmul : (((List.filter (fun v => !A.elem v && !B.elem v) vs).length + 1 : Nat) : Int) *
            atomFormula D c1 c2 (A.length + 1) B.length =
            ((List.filter (fun v => !A.elem v && !B.elem v) vs).length : Int) *
              atomFormula D c1 c2 (A.length + 1) B.length +
            atomFormula D c1 c2 (A.length + 1) B.length := by
          rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
        rw [hmul]; omega

private theorem filter_disjoint_sum_le (e : List Nat) (p q : Nat → Bool)
    (hdisj : ∀ x, !(p x && q x) = true) :
    (e.filter p).length + (e.filter q).length ≤ e.length := by
  induction e with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    have hd := hdisj x
    cases hp : p x <;> cases hq : q x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · rw [hp, hq] at hd; cases hd

private theorem filter_mem_le_card {e A : List Nat} (he : e.Nodup) :
    (e.filter (fun v => A.elem v)).length ≤ A.length := by
  have hnod : (e.filter (fun v => A.elem v)).Nodup := by
    induction e with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at he
      simp only [List.filter_cons]
      cases A.elem x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih he.2
      · simp only [↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => he.1 (List.mem_filter.mp hm).1, ih he.2⟩
  exact hnod.length_le_of_subset (fun x hx => List.mem_of_elem_eq_true (List.mem_filter.mp hx).2)

/-! ### 4. Core Positivity Lemmas for `denomKT`, `c1KT`, `c2KT` -/

private theorem two_mul_choose2 (b : Nat) : 2 * (b * (b - 1) / 2) = b * (b - 1) := by
  have heven : b * (b - 1) % 2 = 0 := by
    cases b with
    | zero => rfl
    | succ n =>
      rw [Nat.add_sub_cancel]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have : (n + 1) * n % 2 = ((n + 1) % 2 * (n % 2)) % 2 := Nat.mul_mod (n + 1) n 2
        rw [h0] at this; omega
      · have : (n + 1) * n % 2 = ((n + 1) % 2 * (n % 2)) % 2 := Nat.mul_mod (n + 1) n 2
        have h2 : (n + 1) % 2 = 0 := by omega
        rw [h2] at this; omega
  omega

private theorem atom0_nat_id (m b u : Nat) :
    ((m + 1) * m * (b + u) * (b + u) + (m + 2) * (m + 1) * (b + u) + 2 * (m + 2)) +
      (b * (b - 1)) * ((m + 1) * m) =
    b * (2 * (m + 1) * (m * (b + u) + 1)) +
      ((m + 1) * m * u * (u + 1) + 2 * (m + 1) * u + 2 * (m + 2)) := by
  have hbb : b * (b - 1) + b = b * b := by
    cases b with
    | zero => rfl
    | succ b' => rw [Nat.add_sub_cancel, Nat.mul_succ]
  let P := (m + 1) * m
  let Q := m + 1
  change (P * (b + u) * (b + u) + (m + 2) * Q * (b + u) + 2 * (m + 2)) +
      b * (b - 1) * P =
    b * (2 * Q * (m * (b + u) + 1)) + (P * u * (u + 1) + 2 * Q * u + 2 * (m + 2))
  have e1 : (m + 2) * Q = P + 2 * Q := by
    dsimp only [P, Q]; rw [Nat.add_mul]; ac_rfl
  have e2 : b * (2 * Q * (m * (b + u) + 1)) = 2 * (P * b * b) + 2 * (P * b * u) + 2 * (Q * b) := by
    dsimp only [P, Q]
    rw [Nat.mul_add m b u, Nat.mul_add (2 * (m + 1)), Nat.mul_one, Nat.mul_add (2 * (m + 1)),
        Nat.mul_add b, Nat.mul_add b]
    have a1 : b * (2 * (m + 1) * (m * b)) = 2 * ((m + 1) * m * b * b) := by ac_rfl
    have a2 : b * (2 * (m + 1) * (m * u)) = 2 * ((m + 1) * m * b * u) := by ac_rfl
    have a3 : b * (2 * (m + 1)) = 2 * ((m + 1) * b) := by ac_rfl
    rw [a1, a2, a3]
  have e3 : P * (b + u) * (b + u) = P * b * b + 2 * (P * b * u) + P * u * u := by
    rw [Nat.mul_add P b u, Nat.add_mul (P * b) (P * u) (b + u), Nat.mul_add (P * b), Nat.mul_add (P * u)]
    have a1 : P * u * b = P * b * u := by ac_rfl
    rw [a1]; omega
  have e4 : (P + 2 * Q) * (b + u) = P * b + P * u + 2 * (Q * b) + 2 * (Q * u) := by
    rw [Nat.add_mul P (2 * Q), Nat.mul_add P, Nat.mul_add (2 * Q)]
    have a1 : 2 * Q * b = 2 * (Q * b) := by ac_rfl
    have a2 : 2 * Q * u = 2 * (Q * u) := by ac_rfl
    rw [a1, a2]; omega
  have e5 : b * (b - 1) * P + P * b = P * b * b := by
    calc b * (b - 1) * P + P * b = (b * (b - 1) + b) * P := by rw [Nat.add_mul]; ac_rfl
      _ = b * b * P := by rw [hbb]
      _ = P * b * b := by ac_rfl
  have e6 : P * u * (u + 1) = P * u * u + P * u := by rw [Nat.mul_add, Nat.mul_one]
  have e7 : 2 * Q * u = 2 * (Q * u) := by ac_rfl
  rw [e1, e2, e3, e4, e6, e7]; omega

private theorem atom0_eval_le {k t b : Nat} (hk : 3 ≤ k) (hb : b ≤ t) :
    atomFormula (denomKT k t) (c1KT k t) (c2KT k) 0 b =
      (((k - 1) * (k - 2) * (t - b) * (t - b + 1) + 2 * (k - 1) * (t - b) + 2 * k : Nat) : Int) := by
  simp only [atomFormula, denomKT, c1KT, c2KT]
  have hmul_div : ((b * (b - 1) / 2 : Nat) : Int) * ((2 * (k - 1) * (k - 2) : Nat) : Int) =
      ((b * (b - 1) * ((k - 1) * (k - 2)) : Nat) : Int) := by
    rw [← Int.natCast_mul]
    congr 1
    calc (b * (b - 1) / 2) * (2 * (k - 1) * (k - 2))
        = (2 * (b * (b - 1) / 2)) * ((k - 1) * (k - 2)) := by ac_rfl
      _ = (b * (b - 1)) * ((k - 1) * (k - 2)) := by rw [two_mul_choose2 b]
  rw [hmul_div, ← Int.natCast_mul]
  let m := k - 2
  let u := t - b
  have h1 : k - 1 = m + 1 := by omega
  have h2 : k = m + 2 := by omega
  have ht_eq : t = b + u := by omega
  have hid := atom0_nat_id m b u
  have hEq :
      ((k - 1) * (k - 2) * t * t + k * (k - 1) * t + 2 * k) + b * (b - 1) * ((k - 1) * (k - 2)) =
      b * (2 * (k - 1) * ((k - 2) * t + 1)) +
        ((k - 1) * (k - 2) * (t - b) * (t - b + 1) + 2 * (k - 1) * (t - b) + 2 * k) := by
    change ((k - 1) * m * t * t + k * (k - 1) * t + 2 * k) + b * (b - 1) * ((k - 1) * m) =
      b * (2 * (k - 1) * (m * t + 1)) + ((k - 1) * m * u * (u + 1) + 2 * (k - 1) * u + 2 * k)
    rw [h1, h2, ht_eq]
    exact hid
  omega

private theorem atom_0_nonneg {k t b : Nat} (hk : 3 ≤ k) (hb : b ≤ t + 1) :
    0 ≤ atomFormula (denomKT k t) (c1KT k t) (c2KT k) 0 b := by
  by_cases hbt : b = t + 1
  · subst hbt
    simp only [atomFormula, denomKT, c1KT, c2KT, Nat.add_sub_cancel]
    have hmul_div : (((t + 1) * t / 2 : Nat) : Int) * ((2 * (k - 1) * (k - 2) : Nat) : Int) =
        (((t + 1) * t * ((k - 1) * (k - 2)) : Nat) : Int) := by
      rw [← Int.natCast_mul]
      congr 1
      have h2c : 2 * ((t + 1) * t / 2) = (t + 1) * t := by
        simpa [Nat.add_sub_cancel] using two_mul_choose2 (t + 1)
      calc ((t + 1) * t / 2) * (2 * (k - 1) * (k - 2))
          = (2 * ((t + 1) * t / 2)) * ((k - 1) * (k - 2)) := by ac_rfl
        _ = ((t + 1) * t) * ((k - 1) * (k - 2)) := by rw [h2c]
    rw [hmul_div, ← Int.natCast_mul]
    let m := k - 2
    have h1 : k - 1 = m + 1 := by omega
    have h2 : k = m + 2 := by omega
    have hnat :
        ((m + 1) * m * t * t + (m + 2) * (m + 1) * t + 2 * (m + 2)) + ((t + 1) * t) * ((m + 1) * m) =
        (t + 1) * (2 * (m + 1) * (m * t + 1)) + 2 := by
      let P := (m + 1) * m
      let Q := m + 1
      change (P * t * t + (m + 2) * Q * t + 2 * (m + 2)) + ((t + 1) * t) * P =
        (t + 1) * (2 * Q * (m * t + 1)) + 2
      have e1 : ((t + 1) * t) * P = P * t * t + P * t := by
        rw [Nat.add_mul t 1 t, Nat.one_mul, Nat.add_mul]
        have a1 : t * t * P = P * t * t := by ac_rfl
        have a2 : t * P = P * t := by ac_rfl
        rw [a1, a2]
      have e2 : (m + 2) * Q * t = P * t + 2 * (Q * t) := by
        dsimp only [P, Q]
        rw [Nat.add_mul m 2, Nat.add_mul]
        have a1 : m * (m + 1) * t = (m + 1) * m * t := by ac_rfl
        have a2 : 2 * (m + 1) * t = 2 * ((m + 1) * t) := by ac_rfl
        rw [a1, a2]
      have e3 : (t + 1) * (2 * Q * (m * t + 1)) =
          2 * (P * t * t) + 2 * (P * t) + 2 * (Q * t) + 2 * Q := by
        dsimp only [P, Q]
        rw [Nat.mul_add (2 * (m + 1)), Nat.mul_one, Nat.add_mul t 1, Nat.one_mul, Nat.mul_add t]
        have a1 : t * (2 * (m + 1) * (m * t)) = 2 * ((m + 1) * m * t * t) := by ac_rfl
        have a2 : 2 * (m + 1) * (m * t) = 2 * ((m + 1) * m * t) := by ac_rfl
        have a3 : t * (2 * (m + 1)) = 2 * ((m + 1) * t) := by ac_rfl
        rw [a1, a2, a3]; omega
      rw [e1, e2, e3]; dsimp only [Q]; omega
    have hEq :
        ((k - 1) * (k - 2) * t * t + k * (k - 1) * t + 2 * k) + (t + 1) * t * ((k - 1) * (k - 2)) =
        (t + 1) * (2 * (k - 1) * ((k - 2) * t + 1)) + 2 := by
      change ((k - 1) * m * t * t + k * (k - 1) * t + 2 * k) + (t + 1) * t * ((k - 1) * m) =
        (t + 1) * (2 * (k - 1) * (m * t + 1)) + 2
      rw [h1, h2]; exact hnat
    omega
  · rw [atom0_eval_le hk (by omega)]
    exact Int.natCast_nonneg _

private theorem atom_1_eval {k t b : Nat} (hb : b ≤ t) :
    atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b =
      ((2 * (k - 1) * ((k - 2) * (t - b) + 1) : Nat) : Int) := by
  simp only [atomFormula, c1KT, c2KT]
  rw [← Int.natCast_mul]
  have ht_eq : t = b + (t - b) := by omega
  have hnat : 2 * (k - 1) * ((k - 2) * t + 1) =
      b * (2 * (k - 1) * (k - 2)) + 2 * (k - 1) * ((k - 2) * (t - b) + 1) := by
    conv => lhs; rw [ht_eq]
    rw [Nat.mul_add (k - 2) b (t - b), Nat.add_assoc, Nat.mul_add (2 * (k - 1))]
    have a1 : b * (2 * (k - 1) * (k - 2)) = 2 * (k - 1) * ((k - 2) * b) := by ac_rfl
    rw [a1]
  omega

private theorem atom_1_nonneg {k t b : Nat} (hb : b ≤ t) :
    0 ≤ atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b := by
  rw [atom_1_eval hb]
  exact Int.natCast_nonneg _

private theorem lift_0_nonneg {k t b s : Nat} (hk : 3 ≤ k) (hb : b ≤ t) (hs : s ≤ k) :
    0 ≤ ((k - 1 : Nat) : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 0 b -
        (s : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b := by
  have h1nn := atom_1_nonneg (k := k) hb
  have hmono : (s : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b ≤
      (k : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b := by
    have hdiff : 0 ≤ ((k : Int) - (s : Int)) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b :=
      Int.mul_nonneg (by omega) h1nn
    rw [Int.sub_mul] at hdiff
    omega
  suffices hworst :
      0 ≤ ((k - 1 : Nat) : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 0 b -
          (k : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b by omega
  rw [atom0_eval_le hk hb, atom_1_eval hb, ← Int.natCast_mul, ← Int.natCast_mul]
  let m := k - 2
  let u := t - b
  have h1 : k - 1 = m + 1 := by omega
  have h2 : k = m + 2 := by omega
  suffices hnat :
      (m + 2) * (2 * (m + 1) * (m * u + 1)) ≤
      (m + 1) * ((m + 1) * m * u * (u + 1) + 2 * (m + 1) * u + 2 * (m + 2)) by
    have hnat' :
        k * (2 * (k - 1) * ((k - 2) * (t - b) + 1)) ≤
        (k - 1) * ((k - 1) * (k - 2) * (t - b) * (t - b + 1) + 2 * (k - 1) * (t - b) + 2 * k) := by
      change k * (2 * (k - 1) * (m * u + 1)) ≤
        (k - 1) * ((k - 1) * m * u * (u + 1) + 2 * (k - 1) * u + 2 * k)
      rw [h1, h2]; exact hnat
    omega
  have hfac : (m + 2) * (2 * (m + 1) * (m * u + 1)) = (m + 1) * (2 * (m + 2) * (m * u + 1)) := by
    ac_rfl
  rw [hfac]
  apply Nat.mul_le_mul_left (m + 1)
  cases u with
  | zero => simp
  | succ u' =>
    have hlhs : 2 * (m + 2) * (m * (u' + 1) + 1) =
        2 * (m * m * u') + 2 * (m * m) + 4 * (m * u') + 4 * m + 2 * (m + 2) := by
      rw [Nat.mul_add m u' 1, Nat.mul_one, Nat.mul_add (2 * (m + 2)), Nat.mul_one,
          Nat.mul_add (2 * (m + 2)), Nat.mul_add 2 m 2, Nat.add_mul (2 * m) (2 * 2),
          Nat.add_mul (2 * m) (2 * 2)]
      have a1 : 2 * m * (m * u') = 2 * (m * m * u') := by ac_rfl
      have a2 : 2 * m * m = 2 * (m * m) := by ac_rfl
      have a3 : 2 * 2 * (m * u') = 4 * (m * u') := by ac_rfl
      have a4 : 2 * 2 * m = 4 * m := by ac_rfl
      rw [a1, a2, a3, a4]; omega
    have hrhs : (m + 1) * m * (u' + 1) * (u' + 2) + 2 * (m + 1) * (u' + 1) + 2 * (m + 2) =
        (m * m * u' * u') + 3 * (m * m * u') + 2 * (m * m) +
        (m * u' * u') + 5 * (m * u') + 4 * m + 2 * u' + 2 + 2 * (m + 2) := by
      have e1 : (m + 1) * m = m * m + m := by rw [Nat.add_mul, Nat.one_mul]
      have e2 : (u' + 1) * (u' + 2) = u' * u' + 3 * u' + 2 := by
        rw [Nat.add_mul u' 1, Nat.one_mul, Nat.mul_add u' u' 2]; omega
      have e3 : (m + 1) * m * (u' + 1) * (u' + 2) = (m * m + m) * (u' * u' + 3 * u' + 2) := by
        rw [Nat.mul_assoc, e1, e2]
      have e4 : (m * m + m) * (u' * u' + 3 * u' + 2) =
          (m * m * u' * u') + 3 * (m * m * u') + 2 * (m * m) +
          (m * u' * u') + 3 * (m * u') + 2 * m := by
        rw [Nat.add_mul (m * m) m, Nat.mul_add (m * m), Nat.mul_add (m * m),
            Nat.mul_add m, Nat.mul_add m]
        have a1 : m * m * (u' * u') = m * m * u' * u' := by ac_rfl
        have a2 : m * m * (3 * u') = 3 * (m * m * u') := by ac_rfl
        have a3 : m * m * 2 = 2 * (m * m) := by ac_rfl
        have a4 : m * (u' * u') = m * u' * u' := by ac_rfl
        have a5 : m * (3 * u') = 3 * (m * u') := by ac_rfl
        have a6 : m * 2 = 2 * m := by ac_rfl
        rw [a1, a2, a3, a4, a5, a6]; omega
      have e5 : 2 * (m + 1) * (u' + 1) = 2 * (m * u') + 2 * m + 2 * u' + 2 := by
        rw [Nat.mul_add 2 m 1, Nat.mul_one, Nat.add_mul (2 * m) 2,
            Nat.mul_add (2 * m) u' 1, Nat.mul_one]
        have a1 : 2 * m * u' = 2 * (m * u') := by ac_rfl
        rw [a1]; omega
      rw [e3, e4, e5]; omega
    rw [hlhs, hrhs]
    omega

private theorem lift_1_nonneg {k t b r s : Nat} (hk : 3 ≤ k) (hb : b + 1 ≤ t)
    (hr : r ≤ 1) (hrs : r + s ≤ k) :
    0 ≤ (((k - 1 : Nat) : Int) - (r : Int)) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 1 b -
        (s : Int) * atomFormula (denomKT k t) (c1KT k t) (c2KT k) 2 b := by
  rw [atom_1_eval (by omega)]
  simp only [atomFormula, c2KT]
  let m := k - 2
  let u := t - 1 - b
  have h1 : k - 1 = m + 1 := by omega
  have htb : t - b = u + 1 := by omega
  have hr01 : r = 0 ∨ r = 1 := by omega
  rcases hr01 with rfl | rfl
  · rw [Int.natCast_zero, Int.sub_zero, ← Int.natCast_mul, ← Int.natCast_mul]
    suffices hnat : s * (2 * (m + 1) * m) ≤ (m + 1) * (2 * (m + 1) * (m * (u + 1) + 1)) by
      have hnat' : s * (2 * (k - 1) * (k - 2)) ≤ (k - 1) * (2 * (k - 1) * ((k - 2) * (t - b) + 1)) := by
        change s * (2 * (k - 1) * m) ≤ (k - 1) * (2 * (k - 1) * (m * (t - b) + 1))
        rw [h1, htb]; exact hnat
      omega
    have hsle : s ≤ m + 2 := by omega
    have e1 : s * (2 * (m + 1) * m) = 2 * (m + 1) * (s * m) := by ac_rfl
    have e2 : (m + 1) * (2 * (m + 1) * (m * (u + 1) + 1)) =
        2 * (m + 1) * ((m + 1) * (m * (u + 1) + 1)) := by ac_rfl
    rw [e1, e2]
    apply Nat.mul_le_mul_left
    have hsm : s * m ≤ (m + 2) * m := Nat.mul_le_mul_right m hsle
    have hmu : m + 1 ≤ m * (u + 1) + 1 := by
      have : m * 1 ≤ m * (u + 1) := Nat.mul_le_mul_left m (by omega)
      omega
    have hprod : (m + 1) * (m + 1) ≤ (m + 1) * (m * (u + 1) + 1) :=
      Nat.mul_le_mul_left (m + 1) hmu
    have hsq : (m + 2) * m ≤ (m + 1) * (m + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
    omega
  · have hsub1 : ((k - 1 : Nat) : Int) - ((1 : Nat) : Int) = ((k - 2 : Nat) : Int) := by omega
    rw [hsub1, ← Int.natCast_mul, ← Int.natCast_mul]
    suffices hnat : s * (2 * (m + 1) * m) ≤ m * (2 * (m + 1) * (m * (u + 1) + 1)) by
      have hnat' : s * (2 * (k - 1) * (k - 2)) ≤ (k - 2) * (2 * (k - 1) * ((k - 2) * (t - b) + 1)) := by
        change s * (2 * (k - 1) * m) ≤ m * (2 * (k - 1) * (m * (t - b) + 1))
        rw [h1, htb]; exact hnat
      omega
    have hsle : s ≤ m + 1 := by omega
    have e1 : s * (2 * (m + 1) * m) = (2 * (m + 1) * m) * s := by ac_rfl
    have e2 : m * (2 * (m + 1) * (m * (u + 1) + 1)) = (2 * (m + 1) * m) * (m * (u + 1) + 1) := by
      ac_rfl
    rw [e1, e2]
    apply Nat.mul_le_mul_left
    have : m * 1 ≤ m * (u + 1) := Nat.mul_le_mul_left m (by omega)
    omega

/-! ### 5. Main Theorem 1: Universal All-Round Sherali-Adams Integrality Gap (`P5 Q7`) -/

theorem sa_t_integrality_gap_all_k {k t N : Nat} (hk : 3 ≤ k) (_ht : 1 ≤ t) :
    SATFeasible k t N (denomKT k t) (twoMoment (denomKT k t) (c1KT k t) (c2KT k)) ∧
    objSA N (twoMoment (denomKT k t) (c1KT k t) (c2KT k)) = (c1KT k t : Int) * (N : Int) := by
  let D := denomKT k t
  let c1 := c1KT k t
  let c2 := c2KT k
  refine ⟨?_, ?_⟩
  · refine
      { D_pos := by dsimp only [D, denomKT]; omega
        ext := twoMoment_ext D c1 c2
        empty_eq := rfl
        ap_zero := fun a d S hd _ hsub => by
          unfold twoMoment
          have h3 : k ≤ (dedup S).length := by
            rw [← apList_length a d k]
            exact (apList_nodup hd k).length_le_of_subset (fun x hx => (mem_dedup S x).mpr (hsub x hx))
          cases hlen : (dedup S).length with
          | zero => omega
          | succ n =>
            cases n with
            | zero => omega
            | succ m =>
              cases m with
              | zero => omega
              | succ _ => rfl
        atom_nonneg := fun A B hA hB hdisj _ _ hlen => by
          rw [atomSum_twoMoment D c1 c2 B A hA hB hdisj]
          cases hAl : A.length with
          | zero => exact atom_0_nonneg hk (by omega)
          | succ n =>
            cases n with
            | zero => exact atom_1_nonneg (k := k) (by omega)
            | succ m =>
              cases m with
              | zero => simp [atomFormula]
              | succ _ => simp [atomFormula]
        lift_nonneg := fun a d hd _ A B hA hB hdisj _ _ hlen => by
          unfold liftAP
          rw [atomSum_twoMoment D c1 c2 B A hA hB hdisj,
              sumList_map_edge D c1 c2 hA hB hdisj (apList a d k)]
          let e := apList a d k
          let r := (e.filter (fun v => A.elem v)).length
          let s := (e.filter (fun v => !(A.elem v) && !(B.elem v))).length
          have he_nod : e.Nodup := apList_nodup hd k
          have he_len : e.length = k := apList_length a d k
          have hrs : r + s ≤ k := by
            rw [← he_len]
            exact filter_disjoint_sum_le e (fun v => A.elem v) (fun v => !(A.elem v) && !(B.elem v))
              (fun x => by cases A.elem x <;> cases B.elem x <;> rfl)
          have hrA : r ≤ A.length := filter_mem_le_card he_nod
          change 0 ≤ ((k - 1 : Nat) : Int) * atomFormula D c1 c2 A.length B.length -
            ((r : Int) * atomFormula D c1 c2 A.length B.length +
             (s : Int) * atomFormula D c1 c2 (A.length + 1) B.length)
          have hrew : ((k - 1 : Nat) : Int) * atomFormula D c1 c2 A.length B.length -
              ((r : Int) * atomFormula D c1 c2 A.length B.length +
               (s : Int) * atomFormula D c1 c2 (A.length + 1) B.length) =
              (((k - 1 : Nat) : Int) - (r : Int)) * atomFormula D c1 c2 A.length B.length -
              (s : Int) * atomFormula D c1 c2 (A.length + 1) B.length := by
            rw [Int.sub_mul]; omega
          rw [hrew]
          cases hAl : A.length with
          | zero =>
            have hr0 : r = 0 := by omega
            rw [hr0, Int.natCast_zero, Int.sub_zero]
            exact lift_0_nonneg hk (by omega) (by omega)
          | succ n =>
            cases n with
            | zero =>
              exact lift_1_nonneg hk (by omega) (by omega) hrs
            | succ m =>
              cases m with
              | zero =>
                simp only [atomFormula]
                have hkr : 0 ≤ ((k - 1 : Nat) : Int) - (r : Int) := by omega
                have hc2 : 0 ≤ (c2 : Int) := Int.natCast_nonneg c2
                have hprod := Int.mul_nonneg hkr hc2
                omega
              | succ _ =>
                simp only [atomFormula]; omega }
  · unfold objSA
    have hstep : ∀ n : Nat, sumR n (fun i => twoMoment D c1 c2 [i]) = (c1 : Int) * (n : Int) := by
      intro n
      induction n with
      | zero => simp [sumR]
      | succ m ih =>
        simp only [sumR, ih]
        have hy1 : twoMoment D c1 c2 [m] = (c1 : Int) := rfl
        rw [hy1, Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
    exact hstep N

/-! ### 6. Main Theorems 2 & 3: Exact `k = 3` Formula & Round-1 General-`k` Formula -/

/-- **Main Theorem 2 (`k = 3`, all rounds `t ≥ 1`):**
    `SA_t(H_3(N)) ≥ (2(t + 1) / (t^2 + 3t + 3)) * N` (`4/7, 6/13, 8/21, 10/31, 12/43, ...`). -/
theorem sa_t_k3_formula {t N : Nat} (ht : 1 ≤ t) :
    ∃ (D : Nat) (y : List Nat → Int),
      SATFeasible 3 t N D y ∧
      ((t * t + 3 * t + 3 : Nat) : Int) * objSA N y = ((2 * (t + 1) : Nat) : Int) * (N : Int) * (D : Int) := by
  obtain ⟨hfeas, hobj⟩ := sa_t_integrality_gap_all_k (k := 3) (t := t) (N := N) (by decide) ht
  refine ⟨denomKT 3 t, twoMoment (denomKT 3 t) (c1KT 3 t) (c2KT 3), hfeas, ?_⟩
  rw [hobj]
  have hD : denomKT 3 t = 2 * (t * t + 3 * t + 3) := by
    unfold denomKT
    have e1 : (3 - 1) * (3 - 2) * t * t = 2 * (t * t) := by
      change 2 * 1 * t * t = 2 * (t * t)
      rw [Nat.mul_one, Nat.mul_assoc]
    have e2 : 3 * (3 - 1) * t = 6 * t := by rfl
    rw [e1, e2]; omega
  have hc1 : c1KT 3 t = 4 * (t + 1) := by
    unfold c1KT
    change 2 * 2 * (1 * t + 1) = 4 * (t + 1)
    omega
  rw [hD, hc1, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
  congr 1
  have e1 : 4 * (t + 1) = 2 * (2 * (t + 1)) := by omega
  rw [e1]; ac_rfl

/-- **Main Theorem 3 (`t = 1`, all `k ≥ 3`):**
    `SA_1(H_k(N)) ≥ ((k - 1)^2 / (k^2 - k + 1)) * N` (`4/7, 9/13, 16/21, 25/31, 36/43, ...`). -/
theorem sa1_general_k_lower {k N : Nat} (hk : 3 ≤ k) :
    ∃ (D : Nat) (y : List Nat → Int),
      SATFeasible k 1 N D y ∧
      ((k * k - k + 1 : Nat) : Int) * objSA N y = (((k - 1) * (k - 1) : Nat) : Int) * (N : Int) * (D : Int) := by
  obtain ⟨hfeas, hobj⟩ := sa_t_integrality_gap_all_k (k := k) (t := 1) (N := N) hk (by decide)
  refine ⟨denomKT k 1, twoMoment (denomKT k 1) (c1KT k 1) (c2KT k), hfeas, ?_⟩
  rw [hobj]
  have hD : denomKT k 1 = 2 * (k * k - k + 1) := by
    unfold denomKT
    let m := k - 2
    have h1 : k - 1 = m + 1 := by omega
    have h2 : k = m + 2 := by omega
    change (k - 1) * m * 1 * 1 + k * (k - 1) * 1 + 2 * k = 2 * (k * k - k + 1)
    rw [h1, h2, Nat.mul_one, Nat.mul_one, Nat.mul_one]
    have e0 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e1 : (m + 1) * m = m * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have e2 : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
    rw [e0, e1, e2]; omega
  have hc1 : c1KT k 1 = 2 * ((k - 1) * (k - 1)) := by
    unfold c1KT
    have h1 : (k - 2) * 1 + 1 = k - 1 := by omega
    rw [h1]; ac_rfl
  rw [hD, hc1, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
  congr 1
  ac_rfl

/-! ### 7. Main Theorem 4: Direct Bridge to Round-2 `UFull` (`P5 Q6`: `[6/13, 0.47450945]`) -/

structure SA2FullFeasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop extends SA2Feasible N D y1 y2 y3 where
  ap2_11 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      y3 a u v + y3 (a + d) u v + y3 (a + 2 * d) u v ≤ 2 * y2 u v
  ap2_10 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      (y2 a u - y3 a u v) + (y2 (a + d) u - y3 (a + d) u v) + (y2 (a + 2 * d) u - y3 (a + 2 * d) u v) ≤
        2 * (y1 u - y2 u v)
  ap2_00 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      (y1 a - y2 a u - y2 a v + y3 a u v) +
      (y1 (a + d) - y2 (a + d) u - y2 (a + d) v + y3 (a + d) u v) +
      (y1 (a + 2 * d) - y2 (a + 2 * d) u - y2 (a + 2 * d) v + y3 (a + 2 * d) u v) ≤
        2 * ((D : Int) - y1 u - y1 v + y2 u v)

def six13_y1 (_ : Nat) : Int := 6
def six13_y2 (i j : Nat) : Int := if i = j then 6 else 2
def six13_y3 (i j k : Nat) : Int :=
  if i = j then (if j = k then 6 else 2)
  else if i = k then 2
  else if j = k then 2
  else 0

/-- **Main Theorem 4 (`P5 Q6` — Exact `6/13` Universal Lower Bound for Round-2 `UFull`):**
    For EVERY `N : Nat`, `(six13_y1, six13_y2, six13_y3)` scaled by `D = 13` satisfies ALL full
    round-2 Sherali-Adams constraints (`SA2FullFeasible`), giving `UFull(N) ≥ (6/13) * N`.
    Paired with `SA2DualSoundness.sa2_limiting_density_26`, this pins `lim U(N)/N ∈ [6/13, 123372457/260000000]`. -/
theorem sa2_full_six_thirteenths (N : Nat) :
    SA2FullFeasible N 13 six13_y1 six13_y2 six13_y3 ∧ sumY1 N six13_y1 = 6 * (N : Int) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => by unfold six13_y2; by_cases h : i = j <;> simp [h, eq_comm]
        y2_diag := fun i _ => by simp [six13_y1, six13_y2]
        y3_symm12 := fun i j k _ _ _ => by
          unfold six13_y3
          by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all <;> omega
        y3_symm23 := fun i j k _ _ _ => by
          unfold six13_y3
          by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all <;> omega
        y3_diag12 := fun i k _ _ => by
          unfold six13_y2 six13_y3; by_cases h : i = k <;> simp [h]
        lo1 := fun _ _ => by unfold six13_y1; omega
        hi1 := fun _ _ => by unfold six13_y1; omega
        atom111 := fun i j k _ _ _ => by
          unfold six13_y3
          by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all
        atom110 := fun i j k _ _ _ => by
          unfold six13_y2 six13_y3
          by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all
        atom100 := fun i j k _ _ _ => by
          unfold six13_y1 six13_y2 six13_y3
          by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all
        atom000 := fun i j k _ _ _ => by
          unfold six13_y1 six13_y2 six13_y3
          by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all
        ap_zero := fun a d hd _ => by
          unfold six13_y3
          have h1 : a ≠ a + d := by omega
          have h2 : a ≠ a + 2 * d := by omega
          have h3 : a + d ≠ a + 2 * d := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        ap_edge := fun _ _ _ _ => by unfold six13_y1; omega
        lift_1 := fun a d m hd _ _ => by
          unfold six13_y1 six13_y2
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            simp_all <;> omega
        lift_0 := fun a d m hd _ _ => by
          unfold six13_y1 six13_y2
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            simp_all <;> omega }
  · intro a d u v hd _ _ _
    unfold six13_y2 six13_y3
    by_cases huv : u = v <;>
      by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : a + d = u <;> by_cases hbv : a + d = v <;>
      by_cases hcu : a + 2 * d = u <;> by_cases hcv : a + 2 * d = v <;>
      simp_all <;> omega
  · intro a d u v hd _ _ _
    unfold six13_y1 six13_y2 six13_y3
    by_cases huv : u = v <;>
      by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : a + d = u <;> by_cases hbv : a + d = v <;>
      by_cases hcu : a + 2 * d = u <;> by_cases hcv : a + 2 * d = v <;>
      simp_all <;> omega
  · intro a d u v hd _ _ _
    unfold six13_y1 six13_y2 six13_y3
    by_cases huv : u = v <;>
      by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : a + d = u <;> by_cases hbv : a + d = v <;>
      by_cases hcu : a + 2 * d = u <;> by_cases hcv : a + 2 * d = v <;>
      simp_all <;> omega
  · unfold sumY1
    have hstep : ∀ n : Nat, sumR n six13_y1 = 6 * (n : Int) := by
      intro n
      induction n with
      | zero => simp [sumR]
      | succ m ih => simp only [sumR, ih, six13_y1]; omega
    exact hstep N

/-! ### 8. Adversarial Negative Control (Anti-Vacuity Check) -/

theorem sa_t_refutes_above_two_thirds_at_3 {t D : Nat} {y : List Nat → Int}
    (h : SATFeasible 3 t 3 D y) : objSA 3 y ≤ 2 * (D : Int) := by
  have hlift := h.lift_nonneg 0 1 (by decide) (by decide) [] [] List.nodup_nil List.nodup_nil
    (by simp) (by simp) (by simp) (by simp)
  have hap : apList 0 1 3 = [0, 1, 2] := rfl
  rw [hap] at hlift
  have hval : liftAP y 3 [0, 1, 2] [] [] = 2 * (D : Int) - (y [0] + y [1] + y [2]) := by
    simp only [liftAP, List.map_cons, List.map_nil, sumList, atomSum, h.empty_eq]
    omega
  rw [hval] at hlift
  have hobj : objSA 3 y = y [0] + y [1] + y [2] := by
    simp only [objSA, sumR]; omega
  omega

/-! ### 9. Strict Quantitative Dominance over Uniform `(k-1)`-Subset Bound -/

/-- For `k = 3` and EVERY round `t ≥ 1`, `2(t+1)/(t^2+3t+3) > 2/(t+3)` strictly! -/
theorem beats_uniform_k3 {t : Nat} (ht : 1 ≤ t) :
    2 * (t * t + 3 * t + 3) < 2 * (t + 1) * (t + 3) := by
  have e1 : (t + 1) * (t + 3) = t * t + 4 * t + 3 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
  rw [Nat.mul_assoc, e1]; omega

/-- For `t = 1` and EVERY `k ≥ 3`, `(k-1)^2/(k^2-k+1) > (k-1)/(k+1)` strictly! -/
theorem beats_uniform_round1 {k : Nat} (hk : 3 ≤ k) :
    (k - 1) * (k * k - k + 1) < (k - 1) * (k - 1) * (k + 1) := by
  have h1 : k * k - k + 1 < (k - 1) * (k + 1) := by
    let m := k - 1
    have hkm : k = m + 1 := by omega
    have hm2 : 2 ≤ m := by omega
    rw [hkm]
    have e1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
    have e2 : m * (m + 1 + 1) = m * m + 2 * m := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have : (m + 1) - 1 = m := by omega
    rw [this, e1, e2]; omega
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h1 (by omega)

#print axioms sa_t_integrality_gap_all_k
#print axioms sa_t_k3_formula
#print axioms sa1_general_k_lower
#print axioms sa2_full_six_thirteenths
#print axioms sa_t_refutes_above_two_thirds_at_3
#print axioms beats_uniform_k3
#print axioms beats_uniform_round1

end SheraliAdamsBarrier
