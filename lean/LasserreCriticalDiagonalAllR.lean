/-!
# Universal Critical-Diagonal All-Order Lasserre / Sum-of-Squares Linear Blindness (`∀ r ≥ 3`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

**Zero-import**, zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly
standard-axiom Lean 4.35.0 formalization establishing **unconditional all-order critical-diagonal
Lasserre (Degree-`2r` Sum-of-Squares) linear blindness** for EVERY relaxation order `r ≥ 3`
and EVERY `(r + 1)`-uniform hypergraph `E` on `[0, N)` with bounded pair-codegree `Δ_2` and
bounded twin-pair codegree `Δ_pt`:

  `L_r(E) ≥ L_r^+(E) ≥ N / m(r, Δ_2, Δ_pt)   (∀ r ≥ 3, ∀ N : Nat)`

crossing the pure-Bernoulli `r = k - 2` barrier (`L_r^+(H_{r+2})`) to the critical diagonal
`r = k - 1` (`k = r + 1`) across **ALL** orders `r = 3, 4, 5, ...` simultaneously.

## Main Theorems
1. **Exact Model & Soundness (`FeasibleLr`, `independent_set_feasible_all_r`)**:
   - Canonical strictly-sorted subset model on `[0, N)` with degree-`≤ 2r` Boolean moments,
     exact hyperedge vanishing, and PSD order-`r` moment matrix `M_r(μ) ⪰ 0`.
   - Every independent set `A ⊆ [0, N)` yields a rank-1 nonnegative feasible point at `D = 1`
     (`L_r^+(E) ≥ α(E)` unconditionally).
2. **Exact Pure-Integer Centered Change of Basis (`quadLr_eq_centered`)**:
   - At `m = q^2 + 1` (`m - 1 = q^2` a perfect integer square) and `D = (m - 1) · m^{2r}`,
     the integer transform `u_A = ∑_{I ⊇ A} m^{r - |I|} v_I` factors `m^{2r}` out of the
     entire moment matrix identically:
       `m^{2r} · quadLr N r (muCrit H m) v = m^{2r} · ∑_{A, B} u_A u_B M_0(A, B)`.
   - Subtracting the single vertex-completion square
       `Q_1(u) = ∑_{z < N} ((m - 1) u({z}) - ∑_{J : J ∪ {z} ∈ E} u(J))^2`
     annihilates **100%** of off-diagonal entries on rows `|A| ≤ 1` (`R_0_empty_ne`, `R_0_one_all`)
     and cancels the `{I, J}` partition of `sharedComp(I ∪ J)` identically.
3. **Isolated-Vertex Cumulant Vanishing & Constructive `N`-Independent Row Cover**:
   - `delta0_eq_zero_of_isolated`: whenever `|S| < 2r` and `b ∈ S` belongs to zero hyperedges
     inside `S`, `δ_0(S) = 0` identically.
   - Constructive finite cover `candRows H I` bounding the number of nonzero off-diagonal
     entries in every row `2 ≤ |I| ≤ r` by an explicit `N`-independent `C_row(r, Δ_2, Δ_pt)`
     (discovering that bounded twin-pair codegree `Δ_pt` is the exact missing invariant for
     `Δ_2 ≥ 2`, while `Δ_2 = 1 ⇒ Δ_pt = 0` automatically for all Steiner systems).
4. **Pure-Integer Weighted Gershgorin & Master Theorem (`lasserre_critical_diagonal_all_r`)**:
   - Integer weights `w_s = q^{r - s}`, `W_s = q^s` (`w_s · W_s = q^r`) close strict weighted
     diagonal dominance with zero square roots and zero fractions for every `r ≥ 3, N : Nat`.
5. **Unconditional Corollaries**:
   - `lasserre_Hkp1_critical_diagonal_all_r`: **`∀ r ≥ 3, ∀ N : Nat, L_r^+(H_{r+1}(N)) ≥ Ω_r(N)`**
     (first unconditional proof for Degree-8 `L_4^+(H_5(N))`, Degree-10 `L_5^+(H_6(N))`, ...).
   - `lasserre_steiner_critical_diagonal_all_r`: every `(r + 1)`-uniform Steiner hypergraph
     (`Δ_2 = 1`, `r ≥ 3`) satisfies `L_r^+(E) ≥ Ω_r(N)`.
   - `lasserre_linesF4_all_n`: Degree-6 SoS barrier `L_3^+(Lines(F_4^n)) ≥ 4^n / m_Steiner(3)`
     for **every** dimension `n ≥ 1` (including explicit `AG(2, 4)` at `n = 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreCriticalDiagonalAllR

/-! ## Section 1. Strictly Sorted Finite Subsets (`List Nat`) & Exact Integer Sums -/

/-- Strictly increasing list of natural numbers (canonical representation of a finite subset). -/
def IsStrict : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ IsStrict (b :: t)

theorem isStrict_nil : IsStrict [] := trivial

theorem isStrict_singleton (x : Nat) : IsStrict [x] := trivial

theorem contains_eq_false_of_not_mem {L : List Nat} {x : Nat} (hx : x ∉ L) :
    L.contains x = false := by
  cases hc : L.contains x
  · rfl
  · exact False.elim (hx (List.contains_iff_mem.mp hc))

theorem isStrict_cons_iff {a : Nat} {t : List Nat} :
    IsStrict (a :: t) ↔ (∀ x ∈ t, a < x) ∧ IsStrict t := by
  induction t generalizing a with
  | nil => simp [IsStrict]
  | cons b l ih =>
    constructor
    · intro ⟨hab, hbt⟩
      have ⟨hbl, hl⟩ := (ih (a := b)).mp hbt
      refine ⟨?_, hbt⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl h => subst h; exact hab
      | inr h => exact Nat.lt_trans hab (hbl x h)
    · intro ⟨halt, hbt⟩
      exact ⟨halt b (List.mem_cons_self ..), hbt⟩

theorem isStrict_tail {a : Nat} {t : List Nat} (h : IsStrict (a :: t)) : IsStrict t :=
  (isStrict_cons_iff.mp h).2

theorem isStrict_head_lt {a : Nat} {t : List Nat} (h : IsStrict (a :: t)) : ∀ x ∈ t, a < x :=
  (isStrict_cons_iff.mp h).1

theorem isStrict_head_not_mem {a : Nat} {t : List Nat} (h : IsStrict (a :: t)) : a ∉ t :=
  fun hm => Nat.lt_irrefl a (isStrict_head_lt h a hm)

theorem isStrict_nodup {L : List Nat} (h : IsStrict L) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    exact ⟨isStrict_head_not_mem h, ih (isStrict_tail h)⟩

theorem isStrict_ext {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B)
    (hm : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b t => exact False.elim (List.not_mem_nil ((hm b).mpr (List.mem_cons_self ..)))
  | cons a t1 ih =>
    cases B with
    | nil => exact False.elim (List.not_mem_nil ((hm a).mp (List.mem_cons_self ..)))
    | cons b t2 =>
      have hab : a = b := by
        have ha : a ∈ b :: t2 := (hm a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: t1 := (hm b).mpr (List.mem_cons_self ..)
        cases List.mem_cons.mp ha with
        | inl h => exact h
        | inr ha' =>
          cases List.mem_cons.mp hb with
          | inl h => exact h.symm
          | inr hb' =>
            have h1 := isStrict_head_lt hB a ha'
            have h2 := isStrict_head_lt hA b hb'
            omega
      subst hab
      congr 1
      apply ih (isStrict_tail hA) (isStrict_tail hB)
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := Nat.ne_of_gt (isStrict_head_lt hA x hx)
        cases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with
        | inl h => exact False.elim (hne h)
        | inr h => exact h
      · intro hx
        have hne : x ≠ a := Nat.ne_of_gt (isStrict_head_lt hB x hx)
        cases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with
        | inl h => exact False.elim (hne h)
        | inr h => exact h

theorem isStrict_filter {p : Nat → Bool} {L : List Nat} (h : IsStrict L) :
    IsStrict (L.filter p) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    simp only [List.filter]
    cases hp : p a
    · exact ih (isStrict_tail h)
    · rw [isStrict_cons_iff]
      refine ⟨fun x hx => isStrict_head_lt h x (List.mem_filter.mp hx).1, ih (isStrict_tail h)⟩

/-- Canonical valid subset of `[0, N)`. -/
def ValidSub (N : Nat) (L : List Nat) : Prop :=
  IsStrict L ∧ ∀ x ∈ L, x < N

/-- Sorted deduplicating insertion `x` into `L`. -/
def sInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t =>
      if x < a then x :: a :: t
      else if x = a then a :: t
      else a :: sInsert x t

theorem mem_sInsert {x y : Nat} {L : List Nat} :
    y ∈ sInsert x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [sInsert]
  | cons a t ih =>
    unfold sInsert
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; simp [List.mem_cons]
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · subst h2; rw [ite_eq_left rfl]; simp only [List.mem_cons]
        constructor
        · intro h
          rcases h with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ht)
        · intro h
          rcases h with rfl | (rfl | ht)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr ht
      · rw [ite_eq_right h2]; simp only [List.mem_cons, ih]
        constructor
        · intro h
          rcases h with rfl | (rfl | ht)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ht)
        · intro h
          rcases h with rfl | (rfl | ht)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ht)

theorem isStrict_sInsert {x : Nat} {L : List Nat} (h : IsStrict L) : IsStrict (sInsert x L) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    unfold sInsert
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; exact ⟨h1, h⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; exact h
      · rw [ite_eq_right h2, isStrict_cons_iff]
        refine ⟨?_, ih (isStrict_tail h)⟩
        intro y hy
        rcases mem_sInsert.mp hy with rfl | ht
        · omega
        · exact isStrict_head_lt h y ht

theorem sInsert_length {x : Nat} {L : List Nat} (h : IsStrict L) :
    (sInsert x L).length = if x ∈ L then L.length else L.length + 1 := by
  induction L with
  | nil => simp [sInsert]
  | cons a t ih =>
    unfold sInsert
    by_cases h1 : x < a
    · rw [ite_eq_left h1]
      have hnm : x ∉ a :: t := by
        intro hm; cases List.mem_cons.mp hm with
        | inl he => omega
        | inr ht => have := isStrict_head_lt h x ht; omega
      rw [ite_eq_right hnm]; rfl
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · subst h2; rw [ite_eq_left rfl, ite_eq_left (List.mem_cons_self ..)]
      · rw [ite_eq_right h2, List.length_cons, ih (isStrict_tail h)]
        have hmem : x ∈ a :: t ↔ x ∈ t := by
          simp only [List.mem_cons]; exact ⟨fun hm => hm.resolve_left h2, Or.inr⟩
        by_cases ht : x ∈ t
        · rw [ite_eq_left ht, ite_eq_left (hmem.mpr ht)]; rfl
        · rw [ite_eq_right ht, ite_eq_right (fun hm => ht (hmem.mp hm))]; rfl

theorem sInsert_of_head_lt {x : Nat} {L : List Nat} (hlt : ∀ y ∈ L, x < y) :
    sInsert x L = x :: L := by
  cases L with
  | nil => rfl
  | cons a t =>
    unfold sInsert; rw [ite_eq_left (hlt a (List.mem_cons_self ..))]

/-- Canonical sorted union, intersection, difference, symmetric difference, and subset test. -/
def sUnion (A B : List Nat) : List Nat := A.foldr sInsert B
def sInter (A B : List Nat) : List Nat := A.filter (fun x => B.contains x)
def sDiff (A B : List Nat) : List Nat := A.filter (fun x => !B.contains x)
def sSymDiff (A B : List Nat) : List Nat := sUnion (sDiff A B) (sDiff B A)
def sSubset (A B : List Nat) : Bool := A.all (fun x => B.contains x)

theorem mem_sUnion {x : Nat} {A B : List Nat} : x ∈ sUnion A B ↔ x ∈ A ∨ x ∈ B := by
  induction A with
  | nil => simp [sUnion]
  | cons a t ih =>
    simp only [sUnion, List.foldr_cons] at ih ⊢
    rw [mem_sInsert, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | (ht | hb)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ht)
      · exact Or.inr hb
    · intro h
      rcases h with (rfl | ht) | hb
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr hb)

theorem isStrict_sUnion {A B : List Nat} (hB : IsStrict B) : IsStrict (sUnion A B) := by
  induction A with
  | nil => exact hB
  | cons a t ih => exact isStrict_sInsert ih

theorem validSub_sUnion {N : Nat} {A B : List Nat} (hA : ValidSub N A) (hB : ValidSub N B) :
    ValidSub N (sUnion A B) :=
  ⟨isStrict_sUnion hB.1, fun x hx =>
    match mem_sUnion.mp hx with
    | Or.inl ha => hA.2 x ha
    | Or.inr hb => hB.2 x hb⟩

theorem sUnion_comm {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    sUnion A B = sUnion B A :=
  isStrict_ext (isStrict_sUnion hB) (isStrict_sUnion hA) (fun x => by
    rw [mem_sUnion, mem_sUnion]; exact ⟨Or.symm, Or.symm⟩)

theorem sUnion_assoc {A B C : List Nat} (_hB : IsStrict B) (hC : IsStrict C) :
    sUnion (sUnion A B) C = sUnion A (sUnion B C) :=
  isStrict_ext (isStrict_sUnion hC) (isStrict_sUnion (isStrict_sUnion hC)) (fun x => by
    rw [mem_sUnion, mem_sUnion, mem_sUnion, mem_sUnion]
    constructor
    · intro h
      rcases h with (ha | hb) | hc
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hc)
    · intro h
      rcases h with ha | (hb | hc)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr hc)

theorem sUnion_self {A : List Nat} (hA : IsStrict A) : sUnion A A = A :=
  isStrict_ext (isStrict_sUnion hA) hA (fun x => by rw [mem_sUnion]; exact ⟨fun h => h.elim id id, Or.inl⟩)

theorem sUnion_nil_left (B : List Nat) : sUnion [] B = B := rfl

theorem sUnion_nil_right {A : List Nat} (hA : IsStrict A) : sUnion A [] = A :=
  isStrict_ext (isStrict_sUnion trivial) hA (fun x => by rw [mem_sUnion]; simp)

theorem mem_sInter {x : Nat} {A B : List Nat} : x ∈ sInter A B ↔ x ∈ A ∧ x ∈ B := by
  simp [sInter, List.mem_filter]

theorem isStrict_sInter {A B : List Nat} (hA : IsStrict A) : IsStrict (sInter A B) :=
  isStrict_filter hA

theorem sInter_comm {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    sInter A B = sInter B A :=
  isStrict_ext (isStrict_sInter hA) (isStrict_sInter hB) (fun x => by
    rw [mem_sInter, mem_sInter]; exact ⟨And.symm, And.symm⟩)

theorem mem_sDiff {x : Nat} {A B : List Nat} : x ∈ sDiff A B ↔ x ∈ A ∧ x ∉ B := by
  simp [sDiff, List.mem_filter]

theorem isStrict_sDiff {A B : List Nat} (hA : IsStrict A) : IsStrict (sDiff A B) :=
  isStrict_filter hA

theorem mem_sSymDiff {x : Nat} {A B : List Nat} :
    x ∈ sSymDiff A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  rw [sSymDiff, mem_sUnion, mem_sDiff, mem_sDiff]

theorem isStrict_sSymDiff {A B : List Nat} (hB : IsStrict B) : IsStrict (sSymDiff A B) :=
  isStrict_sUnion (isStrict_sDiff hB)

theorem sSymDiff_comm {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    sSymDiff A B = sSymDiff B A :=
  isStrict_ext (isStrict_sSymDiff hB) (isStrict_sSymDiff hA) (fun x => by
    rw [mem_sSymDiff, mem_sSymDiff]; exact ⟨Or.symm, Or.symm⟩)

theorem sSubset_iff {A B : List Nat} : sSubset A B = true ↔ ∀ x ∈ A, x ∈ B := by
  simp [sSubset, List.all_eq_true]

theorem length_sUnion_add_sInter {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    (sUnion A B).length + (sInter A B).length = A.length + B.length := by
  induction A with
  | nil => simp [sUnion, sInter]
  | cons a t ih =>
    have ht := isStrict_tail hA
    have hna : a ∉ t := isStrict_head_not_mem hA
    have ih' := ih ht
    change (sInsert a (sUnion t B)).length + (sInter (a :: t) B).length = (a :: t).length + B.length
    rw [sInsert_length (isStrict_sUnion hB)]
    have hmem : a ∈ sUnion t B ↔ a ∈ B := by
      rw [mem_sUnion]; exact ⟨fun h => h.resolve_left hna, Or.inr⟩
    simp only [sInter, List.filter_cons, List.length_cons]
    cases hc : B.contains a
    · have hnb : a ∉ B := by intro hb; rw [List.contains_iff_mem.mpr hb] at hc; cases hc
      rw [ite_eq_right (fun hm => hnb (hmem.mp hm))]
      simp only [Bool.false_eq_true, ite_false]
      change (sUnion t B).length + 1 + (sInter t B).length = t.length + 1 + B.length
      omega
    · have hb : a ∈ B := List.contains_iff_mem.mp hc
      rw [ite_eq_left (hmem.mpr hb)]
      simp only [ite_true, List.length_cons]
      change (sUnion t B).length + ((sInter t B).length + 1) = t.length + 1 + B.length
      omega

theorem length_sDiff_add_sInter (A B : List Nat) :
    (sDiff A B).length + (sInter A B).length = A.length := by
  induction A with
  | nil => rfl
  | cons a t ih =>
    simp only [sDiff, sInter, List.filter_cons, List.length_cons]
    cases B.contains a
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      change ((sDiff t B).length + 1) + (sInter t B).length = t.length + 1
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      change (sDiff t B).length + ((sInter t B).length + 1) = t.length + 1
      omega

theorem length_sUnion_le {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    (sUnion A B).length ≤ A.length + B.length := by
  have := length_sUnion_add_sInter hA hB; omega

theorem length_le_of_subset {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B)
    (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  have h1 : sInter A B = A := isStrict_ext (isStrict_sInter hA) hA (fun x => by
    rw [mem_sInter]; exact ⟨fun h => h.1, fun hx => ⟨hx, hsub x hx⟩⟩)
  have h2 : sInter B A = A := by rw [sInter_comm hB hA]; exact h1
  have h3 := length_sDiff_add_sInter B A
  rw [h2] at h3; omega

theorem eq_of_subset_length {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B)
    (hsub : ∀ x ∈ A, x ∈ B) (hlen : A.length = B.length) : A = B := by
  have h1 : sInter B A = A := isStrict_ext (isStrict_sInter hB) hA (fun x => by
    rw [mem_sInter]; exact ⟨fun h => h.2, fun hx => ⟨hsub x hx, hx⟩⟩)
  have h2 := length_sDiff_add_sInter B A
  rw [h1, hlen] at h2
  have hdiff0 : (sDiff B A).length = 0 := by omega
  have hdiff_nil : sDiff B A = [] := List.eq_nil_of_length_eq_zero hdiff0
  apply isStrict_ext hA hB; intro x
  refine ⟨hsub x, fun hx => ?_⟩
  by_cases hxa : x ∈ A
  · exact hxa
  · have : x ∈ sDiff B A := mem_sDiff.mpr ⟨hx, hxa⟩
    rw [hdiff_nil] at this; cases this

theorem length_sSymDiff_eq {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    (sSymDiff A B).length + 2 * (sInter A B).length = A.length + B.length := by
  have hdisj : sInter (sDiff A B) (sDiff B A) = [] := by
    apply isStrict_ext (isStrict_sInter (isStrict_sDiff hA)) isStrict_nil
    intro x; rw [mem_sInter, mem_sDiff, mem_sDiff]
    simp only [List.not_mem_nil, iff_false, not_and]
    intro ⟨_, hnb⟩ hb _; exact hnb hb
  have hu := length_sUnion_add_sInter (isStrict_sDiff (B := B) hA) (isStrict_sDiff (B := A) hB)
  rw [hdisj, List.length_nil, Nat.add_zero] at hu
  have dA := length_sDiff_add_sInter A B
  have dB := length_sDiff_add_sInter B A
  rw [sInter_comm hB hA] at dB
  unfold sSymDiff; omega

/-! ### Enumerating All Subsets (`subsetsOfSize`, `allRows`, `powerset`) -/

/-- Exact list of all strictly increasing `k`-element subsets of `[0, N)`. -/
def subsetsOfSize : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
      subsetsOfSize n (k + 1) ++ (subsetsOfSize n k).map (fun L => L ++ [n])

theorem isStrict_append_singleton {L : List Nat} {n : Nat} (hL : IsStrict L) (hlt : ∀ x ∈ L, x < n) :
    IsStrict (L ++ [n]) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    rw [List.cons_append, isStrict_cons_iff]
    refine ⟨?_, ih (isStrict_tail hL) (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
    intro x hx
    cases List.mem_append.mp hx with
    | inl hm => exact isStrict_head_lt hL x hm
    | inr hm =>
      cases List.mem_singleton.mp hm
      exact hlt a (List.mem_cons_self ..)

theorem validSub_of_mem_subsetsOfSize : ∀ {N k : Nat} {L : List Nat},
    L ∈ subsetsOfSize N k → ValidSub N L ∧ L.length = k
  | _, 0, L, h => by
    simp only [subsetsOfSize, List.mem_singleton] at h
    subst h; exact ⟨⟨trivial, fun _ hm => nomatch hm⟩, rfl⟩
  | 0, _ + 1, _, h => by simp [subsetsOfSize] at h
  | n + 1, k + 1, L, h => by
    simp only [subsetsOfSize, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨M, hM, rfl⟩
    · have ⟨⟨hs, hlt⟩, hlen⟩ := validSub_of_mem_subsetsOfSize h1
      exact ⟨⟨hs, fun x hx => Nat.lt_succ_of_lt (hlt x hx)⟩, hlen⟩
    · have ⟨⟨hs, hlt⟩, hlen⟩ := validSub_of_mem_subsetsOfSize hM
      refine ⟨⟨isStrict_append_singleton hs hlt, fun x hx => ?_⟩, by simp [hlen]⟩
      cases List.mem_append.mp hx with
      | inl hm => exact Nat.lt_succ_of_lt (hlt x hm)
      | inr hm => rw [List.mem_singleton.mp hm]; exact Nat.lt_succ_self n

theorem mem_subsetsOfSize_of_valid : ∀ {N k : Nat} {L : List Nat},
    ValidSub N L → L.length = k → L ∈ subsetsOfSize N k
  | _, 0, L, _, hlen => by
    have hnil := List.eq_nil_of_length_eq_zero hlen
    subst hnil; simp [subsetsOfSize]
  | 0, k + 1, L, hval, hlen => by
    cases L with
    | nil => simp at hlen
    | cons a _ => have := hval.2 a (List.mem_cons_self ..); omega
  | n + 1, k + 1, L, ⟨hs, hlt⟩, hlen => by
    simp only [subsetsOfSize, List.mem_append, List.mem_map]
    by_cases hmem : n ∈ L
    · right
      -- Since `L` is strictly increasing and all elements `< n + 1`, `n` must be the last element!
      let M := L.filter (fun x => decide (x < n))
      have hM_val : ValidSub n M := ⟨isStrict_filter hs, fun x hx =>
        of_decide_eq_true (List.mem_filter.mp hx).2⟩
      have hMn : M ++ [n] = L := by
        apply isStrict_ext (isStrict_append_singleton hM_val.1 hM_val.2) hs
        intro x
        rw [List.mem_append, List.mem_singleton, List.mem_filter]
        constructor
        · intro h
          rcases h with ⟨hx, _⟩ | rfl
          · exact hx
          · exact hmem
        · intro hx
          have hxn := hlt x hx
          by_cases he : x = n
          · exact Or.inr he
          · exact Or.inl ⟨hx, decide_eq_true (by omega)⟩
      have hM_len : M.length = k := by
        have hlen' := congrArg List.length hMn
        simp only [List.length_append, List.length_singleton] at hlen'; omega
      exact ⟨M, mem_subsetsOfSize_of_valid hM_val hM_len, hMn⟩
    · left
      exact mem_subsetsOfSize_of_valid ⟨hs, fun x hx => by
        have := hlt x hx; have hne : x ≠ n := fun h => hmem (h ▸ hx); omega⟩ hlen

theorem nodup_map_of_inj_on_aux {α β : Type} {L : List α} (hnd : L.Nodup) {f : α → β}
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have hya : y = a := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact hnd.1 (hya ▸ hy)

theorem nodup_subsetsOfSize : ∀ (N k : Nat), (subsetsOfSize N k).Nodup
  | _, 0 => by simp [subsetsOfSize]
  | 0, _ + 1 => by simp [subsetsOfSize]
  | n + 1, k + 1 => by
    simp only [subsetsOfSize]
    rw [List.nodup_append]
    refine ⟨nodup_subsetsOfSize n (k + 1), ?_, ?_⟩
    · exact nodup_map_of_inj_on_aux (nodup_subsetsOfSize n k) (fun _ _ _ _ h => List.append_inj_left' h rfl)
    · intro A hA B hB heq
      subst heq
      rcases List.mem_map.mp hB with ⟨M, _, hM⟩
      have hn : n ∈ A := hM ▸ List.mem_append_right M (List.mem_cons_self ..)
      have hlt := (validSub_of_mem_subsetsOfSize hA).1.2 n hn
      omega

/-- All canonical rows `I ⊆ [0, N)` of size `≤ r`. -/
def allRowsAux (N : Nat) : Nat → List (List Nat)
  | 0 => subsetsOfSize N 0
  | k + 1 => allRowsAux N k ++ subsetsOfSize N (k + 1)

def allRows (N r : Nat) : List (List Nat) := allRowsAux N r

theorem mem_allRows_iff {N r : Nat} {L : List Nat} :
    L ∈ allRows N r ↔ ValidSub N L ∧ L.length ≤ r := by
  unfold allRows
  induction r with
  | zero =>
    simp only [allRowsAux]
    exact ⟨fun h => let ⟨hv, hl⟩ := validSub_of_mem_subsetsOfSize h; ⟨hv, by omega⟩,
           fun ⟨hv, hl⟩ => mem_subsetsOfSize_of_valid hv (by omega)⟩
  | succ k ih =>
    simp only [allRowsAux, List.mem_append, ih]
    constructor
    · intro h
      rcases h with ⟨hv, hl⟩ | h2
      · exact ⟨hv, by omega⟩
      · have ⟨hv, hl⟩ := validSub_of_mem_subsetsOfSize h2; exact ⟨hv, by omega⟩
    · intro ⟨hv, hl⟩
      by_cases he : L.length = k + 1
      · exact Or.inr (mem_subsetsOfSize_of_valid hv he)
      · exact Or.inl ⟨hv, by omega⟩

theorem nodup_allRows (N r : Nat) : (allRows N r).Nodup := by
  unfold allRows
  induction r with
  | zero => exact nodup_subsetsOfSize N 0
  | succ k ih =>
    simp only [allRowsAux]
    rw [List.nodup_append]
    refine ⟨ih, nodup_subsetsOfSize N (k + 1), fun A hA B hB heq => ?_⟩
    subst heq
    have h1 := (mem_allRows_iff.mp hA).2
    have h2 := (validSub_of_mem_subsetsOfSize hB).2
    omega

/-- Exact powerset of a list `L` preserving element order (`(powerset L).length = 2 ^ L.length`). -/
def powerset : List Nat → List (List Nat)
  | [] => [[]]
  | a :: t => powerset t ++ (powerset t).map (a :: ·)

theorem length_powerset (L : List Nat) : (powerset L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [powerset, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem mem_powerset_iff {L K : List Nat} (hL : IsStrict L) :
    K ∈ powerset L ↔ IsStrict K ∧ ∀ x ∈ K, x ∈ L := by
  induction L generalizing K with
  | nil =>
    simp only [powerset, List.mem_singleton]
    constructor
    · intro h; subst h; exact ⟨trivial, fun _ hm => nomatch hm⟩
    · intro ⟨_, hsub⟩
      cases K with
      | nil => rfl
      | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
  | cons a t ih =>
    simp only [powerset, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with h1 | ⟨K', hK', rfl⟩
      · have ⟨hs, hsub⟩ := (ih (isStrict_tail hL)).mp h1
        exact ⟨hs, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
      · have ⟨hs, hsub⟩ := (ih (isStrict_tail hL)).mp hK'
        refine ⟨isStrict_cons_iff.mpr ⟨fun x hx => isStrict_head_lt hL x (hsub x hx), hs⟩, ?_⟩
        intro x hx
        cases List.mem_cons.mp hx with
        | inl he => subst he; exact List.mem_cons_self ..
        | inr hm => exact List.mem_cons_of_mem a (hsub x hm)
    · intro ⟨hK, hsub⟩
      by_cases ha : a ∈ K
      · right
        cases K with
        | nil => cases ha
        | cons b tK =>
          have hba : b = a := by
            cases List.mem_cons.mp (hsub b (List.mem_cons_self ..)) with
            | inl h => exact h
            | inr hbt =>
              have hlt1 := isStrict_head_lt hL b hbt
              cases List.mem_cons.mp ha with
              | inl h => exact h.symm
              | inr hat => have hlt2 := isStrict_head_lt hK a hat; omega
          subst hba
          refine ⟨tK, (ih (isStrict_tail hL)).mpr ⟨isStrict_tail hK, fun x hx => ?_⟩, rfl⟩
          have hne : x ≠ b := Nat.ne_of_gt (isStrict_head_lt hK x hx)
          exact (List.mem_cons.mp (hsub x (List.mem_cons_of_mem b hx))).resolve_left hne
      · left
        refine (ih (isStrict_tail hL)).mpr ⟨hK, fun x hx => ?_⟩
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        exact (List.mem_cons.mp (hsub x hx)).resolve_left hne

theorem nodup_powerset {L : List Nat} (hL : IsStrict L) : (powerset L).Nodup := by
  induction L with
  | nil => simp [powerset]
  | cons a t ih =>
    simp only [powerset]
    rw [List.nodup_append]
    refine ⟨ih (isStrict_tail hL), nodup_map_of_inj_on_aux (ih (isStrict_tail hL)) (fun _ _ _ _ h => (List.cons.inj h).2), ?_⟩
    intro A hA B hB heq; subst heq
    rcases List.mem_map.mp hB with ⟨K, _, hK⟩
    have haA : a ∈ A := hK ▸ List.mem_cons_self ..
    have haT : a ∈ t := ((mem_powerset_iff (isStrict_tail hL)).mp hA).2 a haA
    exact isStrict_head_not_mem hL haT

/-! ### Elementary Integer Sums Over Lists (`listSum`) -/

def listSum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem listSum_nil {α : Type} (f : α → Int) : listSum [] f = 0 := rfl

theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    listSum (x :: xs) f = f x + listSum xs f := rfl

theorem listSum_append {α : Type} (A B : List α) (f : α → Int) :
    listSum (A ++ B) f = listSum A f + listSum B f := by
  induction A with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.cons_append, listSum_cons, ih]; omega

theorem listSum_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    listSum (L.map g) f = listSum L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum_cons, ih]

theorem listSum_congr {α : Type} {L : List α} {f g : α → Int} (h : ∀ x ∈ L, f x = g x) :
    listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_add {α : Type} (L : List α) (f g : α → Int) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum_cons, ih]; omega

theorem listSum_sub {α : Type} (L : List α) (f g : α → Int) :
    listSum L (fun x => f x - g x) = listSum L f - listSum L g := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum_cons, ih]; omega

theorem listSum_neg {α : Type} (L : List α) (f : α → Int) :
    listSum L (fun x => -(f x)) = -(listSum L f) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum_cons, ih]; omega

theorem listSum_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    listSum L (fun x => c * f x) = c * listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum_cons, ih, Int.mul_add]

theorem listSum_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    listSum L (fun x => f x * c) = listSum L f * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum_cons, ih, Int.add_mul]

theorem listSum_const {α : Type} (L : List α) (c : Int) :
    listSum L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum_cons, List.length_cons, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

theorem listSum_eq_zero {α : Type} {L : List α} {f : α → Int} (h : ∀ x ∈ L, f x = 0) :
    listSum L f = 0 := by
  rw [listSum_congr h, listSum_const, Int.mul_zero]

theorem listSum_nonneg {α : Type} {L : List α} {f : α → Int} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listSum_le {α : Type} {L : List α} {f g : α → Int} (h : ∀ x ∈ L, f x ≤ g x) :
    listSum L f ≤ listSum L g := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listSum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    listSum A (fun x => listSum B (fun y => f x y)) =
    listSum B (fun y => listSum A (fun x => f x y)) := by
  induction A with
  | nil => simp only [listSum_nil]; symm; exact listSum_eq_zero (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [listSum_cons, ih, ← listSum_add]

theorem listSum_single {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {a : α}
    (ha : a ∈ L) (f : α → Int) :
    listSum L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [listSum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hz : listSum xs (fun y => if y = x then f y else 0) = 0 :=
        listSum_eq_zero (fun y hy => ite_eq_right (fun (h : y = x) => hnd.1 (h ▸ hy)))
      rw [ite_eq_left rfl, hz]; omega
    · rw [ite_eq_right hxa, ih hnd.2 ((List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm))]; omega

theorem listSum_filter_eq {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    listSum (L.filter p) f = listSum L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, listSum_cons]
    cases p x <;> simp [listSum_cons, ih]

theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] {L : List α} (hnd : L.Nodup) (x : α) :
    x ∉ L.erase x := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons]
    by_cases hyx : y == x
    · have he : y = x := eq_of_beq hyx
      subst he; rw [ite_eq_left hyx]; exact hnd.1
    · rw [ite_eq_right hyx, List.mem_cons]
      intro hm
      cases hm with
      | inl hxy => exact hyx (beq_iff_eq.mpr hxy.symm)
      | inr hys => exact ih hnd.2 hys

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {A D : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ D) : A.length ≤ D.length := by
  induction A generalizing D with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have haD : a ∈ D := hsub a (List.mem_cons_self ..)
    let D' := D.erase a
    have hsubT : ∀ x ∈ t, x ∈ D' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlenD : D'.length + 1 = D.length := by
      dsimp only [D']
      rw [List.length_erase_of_mem haD]
      have hpos : 0 < D.length := List.length_pos_of_mem haD
      omega
    have := ih hnd.2 hsubT
    simp only [List.length_cons]; omega

theorem nodup_map_of_inj_on {α β : Type} {L : List α} (hnd : L.Nodup) {f : α → β}
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have hya : y = a := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact hnd.1 (hya ▸ hy)

theorem length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ L, (f x).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_perm_of_nodup {α : Type} [DecidableEq α] {L1 L2 : List α}
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hiff : ∀ x, x ∈ L1 ↔ x ∈ L2) (g : α → Int) :
    listSum L1 g = listSum L2 g := by
  induction L1 generalizing L2 with
  | nil =>
    have hnil : L2 = [] := by
      cases L2 with
      | nil => rfl
      | cons x _ => exact False.elim (List.not_mem_nil ((hiff x).mpr (List.mem_cons_self ..)))
    rw [hnil]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd1
    have hx2 : x ∈ L2 := (hiff x).mp (List.mem_cons_self ..)
    have herase : ∀ (M : List α), x ∈ M → listSum M g = g x + listSum (M.erase x) g := by
      intro M hm
      induction M with
      | nil => cases hm
      | cons y ys ihy =>
        simp only [listSum_cons, List.erase_cons]
        by_cases hyx : y == x
        · have he : y = x := eq_of_beq hyx; subst he; rw [ite_eq_left hyx]
        · rw [ite_eq_right hyx, listSum_cons,
              ihy ((List.mem_cons.mp hm).resolve_left (fun h => hyx (beq_iff_eq.mpr h.symm)))]; omega
    rw [listSum_cons, herase L2 hx2]
    congr 1
    apply ih hnd1.2 (hnd2.erase x)
    intro y
    constructor
    · intro hy
      have hne : y ≠ x := fun h => hnd1.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr ((hiff y).mp (List.mem_cons_of_mem x hy))
    · intro hy
      have hne : y ≠ x := fun h => not_mem_erase_of_nodup hnd2 x (h ▸ hy)
      exact (List.mem_cons.mp ((hiff y).mpr (List.mem_of_mem_erase hy))).resolve_left hne

theorem listSum_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a : α} (ha : a ∈ L) (g : α → Int) :
    listSum L g = g a + listSum (L.erase a) g := by
  induction L with
  | nil => cases ha
  | cons y ys ih =>
    simp only [listSum_cons, List.erase_cons]
    by_cases hya : y == a
    · have he : y = a := eq_of_beq hya; subst he; rw [ite_eq_left hya]
    · rw [ite_eq_right hya, listSum_cons,
          ih ((List.mem_cons.mp ha).resolve_left (fun h => hya (beq_iff_eq.mpr h.symm)))]; omega

theorem listSum_le_cover {α : Type} [DecidableEq α] {L C : List α} (hnd : L.Nodup) {f : α → Int}
    (_hnn : ∀ x ∈ L, 0 ≤ f x) (hsub : ∀ x ∈ L, f x ≠ 0 → x ∈ C) {B : Int}
    (hB : ∀ x ∈ L, f x ≤ B) (hBnn : 0 ≤ B) :
    listSum L f ≤ (C.length : Int) * B := by
  have h1 : listSum L f ≤ listSum (L.filter (fun x => C.contains x)) (fun _ => B) := by
    rw [listSum_filter_eq]
    apply listSum_le; intro x hx
    by_cases hfx : f x = 0
    · rw [hfx]; split <;> omega
    · have hxc : C.contains x = true := List.contains_iff_mem.mpr (hsub x hx hfx)
      rw [ite_eq_left hxc]; exact hB x hx
  have hlen : (L.filter (fun x => C.contains x)).length ≤ C.length :=
    length_le_of_nodup_subset (hnd.filter _) (fun x hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
  rw [listSum_const] at h1
  have hlenI : ((L.filter (fun x => C.contains x)).length : Int) ≤ (C.length : Int) :=
    Int.ofNat_le.mpr hlen
  have hmul := Int.mul_le_mul_of_nonneg_right hlenI hBnn
  omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h1 := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x)
    rw [Int.neg_mul_neg] at h1; exact h1

theorem abs_int_def (x : Int) : (Int.natAbs x : Int) = if 0 ≤ x then x else -x := by
  cases x with
  | ofNat _ => simp
  | negSucc n =>
    have h : ¬ (0 ≤ Int.negSucc n) := by omega
    rw [ite_eq_right h]; rfl

theorem natAbs_add_le (x y : Int) : (Int.natAbs (x + y) : Int) ≤ (Int.natAbs x : Int) + (Int.natAbs y : Int) := by
  have hx := abs_int_def x; have hy := abs_int_def y; have hxy := abs_int_def (x + y)
  split at hx <;> split at hy <;> split at hxy <;> omega

theorem natAbs_sub_le (x y : Int) : (Int.natAbs (x - y) : Int) ≤ (Int.natAbs x : Int) + (Int.natAbs y : Int) := by
  have hx := abs_int_def x; have hy := abs_int_def y; have hxy := abs_int_def (x - y)
  split at hx <;> split at hy <;> split at hxy <;> omega

theorem natAbs_mul_eq (x y : Int) : (Int.natAbs (x * y) : Int) = (Int.natAbs x : Int) * (Int.natAbs y : Int) := by
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem natAbs_listSum_le {α : Type} (L : List α) (f : α → Int) :
    (Int.natAbs (listSum L f) : Int) ≤ listSum L (fun x => (Int.natAbs (f x) : Int)) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum_cons]
    have := natAbs_add_le (f x) (listSum xs f)
    omega

def negOnePow (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem natAbs_negOnePow (k : Nat) : (Int.natAbs (negOnePow k) : Int) = 1 := by
  unfold negOnePow; split <;> decide

theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = -(negOnePow k) := by
  unfold negOnePow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left h, ite_eq_right h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right h, ite_eq_left h1]; decide

/-- **Pure-Integer Weighted Cauchy–Schwarz** (zero square roots, zero fractions!):
    If `wA * WA = Q` and `wB * WB = Q` with `wA > 0, wB > 0, Q > 0`, then
      `-(|r| * (wB * WA * x^2 + wA * WB * y^2)) ≤ 2 * Q * (x * y * r)`. -/
theorem weighted_cauchy_schwarz {Q wA WA wB WB : Int}
    (hwA : 0 < wA) (hwB : 0 < wB) (hQ : 0 < Q)
    (heqA : wA * WA = Q) (heqB : wB * WB = Q) (r x y : Int) :
    -((Int.natAbs r : Int) * (wB * WA * (x * x) + wA * WB * (y * y))) ≤ 2 * Q * (x * y * r) := by
  -- Multiply by `wA * wB > 0`: LHS + RHS = `Q * |r| * (wB * x ± wA * y)^2 ≥ 0`!
  have habs := abs_int_def r
  have hwAB : 0 < wA * wB := Int.mul_pos hwA hwB
  let target : Int := 2 * Q * (x * y * r) + (Int.natAbs r : Int) * (wB * WA * (x * x) + wA * WB * (y * y))
  have hmul_nn : 0 ≤ (wA * wB) * target := by
    have hexp : (wA * wB) * target =
        Q * (2 * (wB * x) * (wA * y) * r + (Int.natAbs r : Int) * ((wB * x) * (wB * x) + (wA * y) * (wA * y))) := by
      dsimp only [target]
      rw [Int.mul_add, Int.mul_add]
      have t1 : (wA * wB) * (2 * Q * (x * y * r)) = Q * (2 * (wB * x) * (wA * y) * r) := by ac_rfl
      have t2 : (wA * wB) * ((Int.natAbs r : Int) * (wB * WA * (x * x))) =
                Q * ((Int.natAbs r : Int) * ((wB * x) * (wB * x))) := by
        calc (wA * wB) * ((Int.natAbs r : Int) * (wB * WA * (x * x)))
            = (wA * WA) * ((Int.natAbs r : Int) * ((wB * x) * (wB * x))) := by ac_rfl
          _ = Q * ((Int.natAbs r : Int) * ((wB * x) * (wB * x))) := by rw [heqA]
      have t3 : (wA * wB) * ((Int.natAbs r : Int) * (wA * WB * (y * y))) =
                Q * ((Int.natAbs r : Int) * ((wA * y) * (wA * y))) := by
        calc (wA * wB) * ((Int.natAbs r : Int) * (wA * WB * (y * y)))
            = (wB * WB) * ((Int.natAbs r : Int) * ((wA * y) * (wA * y))) := by ac_rfl
          _ = Q * ((Int.natAbs r : Int) * ((wA * y) * (wA * y))) := by rw [heqB]
      rw [Int.mul_add, Int.mul_add, Int.mul_add, t1, t2, t3, Int.mul_add]
    rw [hexp]
    apply Int.mul_nonneg (by omega)
    let X := wB * x; let Y := wA * y
    change 0 ≤ 2 * X * Y * r + (Int.natAbs r : Int) * (X * X + Y * Y)
    by_cases hr : 0 ≤ r
    · rw [ite_eq_left hr] at habs; rw [habs]
      have hsq : 0 ≤ r * ((X + Y) * (X + Y)) := Int.mul_nonneg hr (sq_nonneg _)
      have h1 : r * ((X + Y) * (X + Y)) = 2 * X * Y * r + r * (X * X + Y * Y) := by
        have hxy : (X + Y) * (X + Y) = (X * X + Y * Y) + (X * Y + X * Y) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y X]; omega
        rw [hxy, Int.mul_add, Int.mul_add, Int.mul_add]
        have h2 : 2 * X * Y * r = r * (X * Y) + r * (X * Y) := by
          have : (2 : Int) = 1 + 1 := rfl
          rw [this, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
          have hc : X * Y * r = r * (X * Y) := by ac_rfl
          rw [hc]
        rw [h2]; omega
      omega
    · rw [ite_eq_right hr] at habs; rw [habs]
      have hmr : 0 ≤ -r := by omega
      have hsq : 0 ≤ (-r) * ((X - Y) * (X - Y)) := Int.mul_nonneg hmr (sq_nonneg _)
      have h1 : (-r) * ((X - Y) * (X - Y)) = 2 * X * Y * r + (-r) * (X * X + Y * Y) := by
        have hxy : (X - Y) * (X - Y) = (X * X + Y * Y) - (X * Y + X * Y) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm Y X]; omega
        rw [hxy, Int.mul_sub, Int.mul_add, Int.mul_add]
        have h2 : 2 * X * Y * r = r * (X * Y) + r * (X * Y) := by
          have : (2 : Int) = 1 + 1 := rfl
          rw [this, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
          have hc : X * Y * r = r * (X * Y) := by ac_rfl
          rw [hc]
        have hnr : (-r) * (X * Y) = -(r * (X * Y)) := Int.neg_mul r (X * Y)
        rw [hnr, h2]; omega
      omega
  by_cases ht : 0 ≤ target
  · dsimp only [target] at ht; omega
  · have hneg : (wA * wB) * target < 0 := Int.mul_neg_of_pos_of_neg hwAB (by omega)
    omega

/-! ## Section 2. Exact Order-`r` Lasserre Model (`BoundedHypergraph`, `FeasibleLr`) & Soundness -/

/-- Check whether `S` contains any `(r + 1)`-uniform hyperedge `E` (via `powerset S`). -/
def hasEdge (isEdge : List Nat → Bool) (S : List Nat) : Bool :=
  (powerset S).any (fun T => isEdge T)

theorem hasEdge_eq_true_iff {isEdge : List Nat → Bool} {S : List Nat} (hS : IsStrict S) :
    hasEdge isEdge S = true ↔ ∃ E, IsStrict E ∧ (∀ x ∈ E, x ∈ S) ∧ isEdge E = true := by
  unfold hasEdge
  rw [List.any_eq_true]
  constructor
  · intro ⟨E, hEm, hEe⟩
    have ⟨hs, hsub⟩ := (mem_powerset_iff hS).mp hEm
    exact ⟨E, hs, hsub, hEe⟩
  · intro ⟨E, hs, hsub, hEe⟩
    exact ⟨E, (mem_powerset_iff hS).mpr ⟨hs, hsub⟩, hEe⟩

theorem hasEdge_mono {isEdge : List Nat → Bool} {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B)
    (hsub : ∀ x ∈ A, x ∈ B) (h : hasEdge isEdge A = true) : hasEdge isEdge B = true := by
  rcases (hasEdge_eq_true_iff hA).mp h with ⟨E, hEs, hEA, hEe⟩
  exact (hasEdge_eq_true_iff hB).mpr ⟨E, hEs, fun x hx => hsub x (hEA x hx), hEe⟩

/-- Order-`r` Lasserre quadratic form `∑_{I, J ∈ allRows N r} v_I v_J μ(I ∪ J)`. -/
def quadLr (N r : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  listSum (allRows N r) (fun I => listSum (allRows N r) (fun J => v I * v J * μ (sUnion I J)))

/-- Order-`r` Lasserre objective `∑_{i < N} μ([i])`. -/
def sumObjLr (N : Nat) (μ : List Nat → Int) : Int :=
  listSum (List.range N) (fun i => μ [i])

/-- Exact integer-scaled Order-`r` Lasserre relaxation `L_r(E)` on an `(r + 1)`-uniform hypergraph. -/
structure FeasibleLr (N r : Nat) (isEdge : List Nat → Bool) (D : Int) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = D
  edge_zero : ∀ S, ValidSub N S → S.length ≤ 2 * r → hasEdge isEdge S = true → μ S = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLr N r μ v

/-- **Soundness / Non-Vacuity**: every independent set `A ⊆ [0, N)` (avoiding all hyperedges)
    yields a nonnegative rank-1 `FeasibleLr N r isEdge 1` point with objective `|A|`. -/
theorem independent_set_feasible_all_r (N r : Nat) (isEdge : List Nat → Bool)
    (ind : Nat → Bool)
    (hind : ∀ E, isEdge E = true → ∃ x ∈ E, ind x = false) :
    let μ : List Nat → Int := fun S => if S.all ind then 1 else 0
    FeasibleLr N r isEdge 1 μ ∧
    (∀ S, 0 ≤ μ S) ∧
    sumObjLr N μ = listSum (List.range N) (fun i => if ind i then 1 else 0) := by
  intro μ
  have hnn : ∀ S, 0 ≤ μ S := fun S => by dsimp only [μ]; split <;> omega
  have hobj : sumObjLr N μ = listSum (List.range N) (fun i => if ind i then 1 else 0) := by
    unfold sumObjLr; apply listSum_congr; intro i _
    dsimp only [μ]; simp [List.all]
  refine ⟨⟨by decide, rfl, ?_, ?_⟩, hnn, hobj⟩
  · intro S hval _ hedge
    rcases (hasEdge_eq_true_iff hval.1).mp hedge with ⟨E, _, hES, hEe⟩
    rcases hind E hEe with ⟨x, hxE, hxf⟩
    have hxS : x ∈ S := hES x hxE
    have hnot : S.all ind = false := by
      cases hall : S.all ind
      · rfl
      · have := List.all_eq_true.mp hall x hxS; rw [hxf] at this; cases this
    dsimp only [μ]; simp [hnot]
  · intro v
    -- Exact rank-1 factorization `quadLr N r μ v = (∑_{I} v I * 1[I.all ind])^2 ≥ 0`!
    have hall_u : ∀ I J, (sUnion I J).all ind = (I.all ind && J.all ind) := by
      intro I J
      cases h1 : (sUnion I J).all ind <;> cases h2 : I.all ind <;> cases h3 : J.all ind <;> try rfl
      · -- `sUnion = false`, `I = true`, `J = true`: contradiction!
        have hex : ∃ x ∈ sUnion I J, ind x = false := by
          rcases List.all_eq_false.mp h1 with ⟨x, hx, hxf⟩
          exact ⟨x, hx, by cases hix : ind x with | false => rfl | true => simp [hix] at hxf⟩
        rcases hex with ⟨x, hx, hxf⟩
        rcases mem_sUnion.mp hx with hI | hJ
        · have := List.all_eq_true.mp h2 x hI; rw [hxf] at this; cases this
        · have := List.all_eq_true.mp h3 x hJ; rw [hxf] at this; cases this
      · have htrue : I.all ind = true := List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h1 x (mem_sUnion.mpr (Or.inl hx)))
        rw [htrue] at h2; cases h2
      · have htrue : I.all ind = true := List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h1 x (mem_sUnion.mpr (Or.inl hx)))
        rw [htrue] at h2; cases h2
      · have htrue : J.all ind = true := List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h1 x (mem_sUnion.mpr (Or.inr hx)))
        rw [htrue] at h3; cases h3
    let s := listSum (allRows N r) (fun I => v I * (if I.all ind then 1 else 0))
    have hq : quadLr N r μ v = s * s := by
      unfold quadLr
      calc listSum (allRows N r) (fun I => listSum (allRows N r) (fun J => v I * v J * μ (sUnion I J)))
          = listSum (allRows N r) (fun I =>
              (v I * (if I.all ind then 1 else 0)) *
              listSum (allRows N r) (fun J => v J * (if J.all ind then 1 else 0))) := by
              apply listSum_congr; intro I _
              rw [← listSum_mul_left]
              apply listSum_congr; intro J _
              dsimp only [μ]; rw [hall_u I J]
              cases I.all ind <;> cases J.all ind <;> simp <;> ac_rfl
        _ = s * s := listSum_mul_right (allRows N r) _ s
    rw [hq]; exact sq_nonneg s

/-- An `(r + 1)`-uniform hypergraph on `[0, N)` (`r ≥ 3`) with bounded pair-codegree `Δ2 ≥ 1`
    and bounded twin-pair codegree `Δpt` (exact invariants for critical-diagonal Lasserre). -/
structure BoundedHypergraph (N r Δ2 Δpt : Nat) where
  hr : 3 ≤ r
  hΔ2 : 1 ≤ Δ2
  isEdge : List Nat → Bool
  edge_valid : ∀ E, isEdge E = true → ValidSub N E ∧ E.length = r + 1
  pair_codeg : ∀ x y, x < y → y < N →
    ((subsetsOfSize N (r + 1)).filter (fun E => isEdge E && E.contains x && E.contains y)).length ≤ Δ2
  pair_twin_codeg : ∀ x y, x < y → y < N →
    ((subsetsOfSize N r).filter (fun J =>
      !J.contains x && !J.contains y && isEdge (sInsert x J) && isEdge (sInsert y J))).length ≤ Δpt

namespace BoundedHypergraph

variable {N r Δ2 Δpt : Nat} (H : BoundedHypergraph N r Δ2 Δpt)

/-- Exact unordered-partition shared-completion count `sharedComp H S` on `E`-free `S` of size `2r`:
    fixes `s0 = S.head` and sums over `r`-subsets `J1` containing `s0` (counting every unordered
    partition `{J1, J2}` of `S` into two `r`-sets ONCE, with zero division by 2!). -/
def sharedComp (S : List Nat) : Int :=
  match S with
  | [] => 0
  | s0 :: rest =>
      listSum ((powerset rest).filter (fun sub => decide (sub.length = r - 1))) (fun sub =>
        let J1 := s0 :: sub
        let J2 := sDiff rest sub
        listSum (List.range N) (fun z =>
          if !S.contains z && H.isEdge (sInsert z J1) && H.isEdge (sInsert z J2) then 1 else 0))

theorem sharedComp_nonneg (S : List Nat) : 0 ≤ H.sharedComp S := by
  unfold sharedComp
  cases S with
  | nil => simp
  | cons s0 rest =>
    apply listSum_nonneg; intro _ _
    apply listSum_nonneg; intro _ _
    split <;> decide

/-- Reduced integer moment `mu0 H m T` (free of `m^{2r}` powers!). -/
def mu0 (m : Int) (T : List Nat) : Int :=
  if hasEdge H.isEdge T then 0
  else if T.length < 2 * r then m - 1
  else (m - 1) + H.sharedComp T

/-- Full integer-scaled degree-`2r` Boolean moment `muCrit H m T` at denominator `D = (m - 1) * m^{2r}`. -/
def muCrit (m : Int) (T : List Nat) : Int :=
  if hasEdge H.isEdge T then 0
  else if T.length < 2 * r then (m - 1) * m ^ (2 * r - T.length)
  else (m - 1) + H.sharedComp T

theorem muCrit_nonneg {m : Int} (hm : 1 ≤ m) (T : List Nat) : 0 ≤ H.muCrit m T := by
  unfold muCrit
  split
  · decide
  · split
    · exact Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
    · have := H.sharedComp_nonneg T; omega

theorem muCrit_norm (m : Int) : H.muCrit m [] = (m - 1) * m ^ (2 * r) := by
  have hno : hasEdge H.isEdge [] = false := by
    cases he : hasEdge H.isEdge []
    · rfl
    · rcases (hasEdge_eq_true_iff isStrict_nil).mp he with ⟨E, _, hsub, hEe⟩
      have hlen := (H.edge_valid E hEe).2
      cases E with
      | nil => simp at hlen
      | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
  have hr := H.hr
  have hpos : ([] : List Nat).length < 2 * r := by simp; omega
  unfold muCrit; rw [ite_eq_right (by rw [hno]; decide), ite_eq_left hpos]; simp

theorem muCrit_edge_zero (m : Int) (S : List Nat) (h : hasEdge H.isEdge S = true) :
    H.muCrit m S = 0 := by
  unfold muCrit; rw [ite_eq_left h]

theorem muCrit_sumObj (m : Int) :
    m * sumObjLr N (H.muCrit m) = (N : Int) * ((m - 1) * m ^ (2 * r)) := by
  have h1 : ∀ i ∈ List.range N, H.muCrit m [i] = (m - 1) * m ^ (2 * r - 1) := by
    intro i _
    have hno : hasEdge H.isEdge [i] = false := by
      cases he : hasEdge H.isEdge [i]
      · rfl
      · rcases (hasEdge_eq_true_iff (isStrict_singleton i)).mp he with ⟨E, hEs, hsub, hEe⟩
        have hlen := (H.edge_valid E hEe).2
        have hle := length_le_of_subset hEs (isStrict_singleton i) hsub
        have := H.hr; simp at hle; omega
    have hlt : ([i] : List Nat).length < 2 * r := by have := H.hr; simp; omega
    unfold muCrit; rw [ite_eq_right (by rw [hno]; decide), ite_eq_left hlt]; rfl
  unfold sumObjLr
  rw [listSum_congr h1, listSum_const, List.length_range]
  have hexp : m * ((m - 1) * m ^ (2 * r - 1)) = (m - 1) * m ^ (2 * r) := by
    have h2r : 2 * r = (2 * r - 1) + 1 := by have := H.hr; omega
    calc m * ((m - 1) * m ^ (2 * r - 1))
        = (m - 1) * (m ^ (2 * r - 1) * m) := by ac_rfl
      _ = (m - 1) * m ^ ((2 * r - 1) + 1) := by rw [Int.pow_succ]
      _ = (m - 1) * m ^ (2 * r) := by rw [← h2r]
  calc m * ((N : Int) * ((m - 1) * m ^ (2 * r - 1)))
      = (N : Int) * (m * ((m - 1) * m ^ (2 * r - 1))) := by ac_rfl
    _ = (N : Int) * ((m - 1) * m ^ (2 * r)) := by rw [hexp]

/-- Key scaling identity: `m^|T| * muCrit H m T = m^(2r) * mu0 H m T` for EVERY `|T| ≤ 2r`! -/
theorem pow_mul_muCrit_eq {m : Int} {T : List Nat} (hlen : T.length ≤ 2 * r) :
    m ^ T.length * H.muCrit m T = m ^ (2 * r) * H.mu0 m T := by
  unfold muCrit mu0
  split
  · simp
  · by_cases hlt : T.length < 2 * r
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hadd : T.length + (2 * r - T.length) = 2 * r := by omega
      calc m ^ T.length * ((m - 1) * m ^ (2 * r - T.length))
          = (m ^ T.length * m ^ (2 * r - T.length)) * (m - 1) := by ac_rfl
        _ = m ^ (T.length + (2 * r - T.length)) * (m - 1) := by rw [← Int.pow_add]
        _ = m ^ (2 * r) * (m - 1) := by rw [hadd]
    · have heq : T.length = 2 * r := by omega
      rw [ite_eq_right hlt, ite_eq_right hlt, heq]

/-! ## Section 3. Pure-Integer Centered Cumulant `delta0` & Exact Change of Basis -/

/-- Pure-integer centered cumulant `δ_0(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} μ_0(T)`. -/
def delta0 (m : Int) (S : List Nat) : Int :=
  listSum (powerset S) (fun T => negOnePow (S.length - T.length) * H.mu0 m T)

/-- Pure-integer centered matrix entry `M_0(A, B)`. -/
def M0 (m : Int) (A B : List Nat) : Int :=
  let C := sInter A B
  let D := sSymDiff A B
  listSum (powerset C) (fun K =>
    (m - 1) ^ (C.length - K.length) * (m - 2) ^ K.length * H.delta0 m (sUnion D K))

/-- **Möbius Inversion** on `powerset U`: `∑_{S ⊆ U} δ_0(S) = μ_0(U)`! -/
theorem listSum_powerset_delta0_gen (f : List Nat → Int) :
    ∀ U : List Nat, IsStrict U →
      listSum (powerset U) (fun S => listSum (powerset S) (fun T => negOnePow (S.length - T.length) * f T)) = f U
  | [], _ => by simp [powerset, listSum, negOnePow]
  | a :: t, hU => by
    have ht := isStrict_tail hU
    rw [show powerset (a :: t) = powerset t ++ (powerset t).map (a :: ·) from rfl,
        listSum_append, listSum_map]
    have h1 := listSum_powerset_delta0_gen f t ht
    -- For `S = a :: S'`, `powerset (a :: S') = powerset S' ++ (powerset S').map (a :: ·)`.
    have h2 : listSum (powerset t) (fun S =>
        listSum (powerset (a :: S)) (fun T => negOnePow ((a :: S).length - T.length) * f T)) =
        listSum (powerset t) (fun S =>
          -(listSum (powerset S) (fun T => negOnePow (S.length - T.length) * f T)) +
          listSum (powerset S) (fun T => negOnePow (S.length - T.length) * f (a :: T))) := by
      apply listSum_congr; intro S hS
      have hSs := ((mem_powerset_iff ht).mp hS).1
      simp only [powerset, listSum_append, listSum_map, List.length_cons]
      have hleft : listSum (powerset S) (fun T => negOnePow (S.length + 1 - T.length) * f T) =
          -(listSum (powerset S) (fun T => negOnePow (S.length - T.length) * f T)) := by
        rw [← listSum_neg]
        apply listSum_congr; intro T hT
        have hTle : T.length ≤ S.length := length_le_of_subset ((mem_powerset_iff hSs).mp hT).1 hSs ((mem_powerset_iff hSs).mp hT).2
        have hsub : S.length + 1 - T.length = (S.length - T.length) + 1 := by omega
        rw [hsub, negOnePow_succ, Int.neg_mul]
      have hright : listSum (powerset S) (fun T => negOnePow (S.length + 1 - (T.length + 1)) * f (a :: T)) =
          listSum (powerset S) (fun T => negOnePow (S.length - T.length) * f (a :: T)) := by
        apply listSum_congr; intro T _
        have hsub : S.length + 1 - (T.length + 1) = S.length - T.length := by omega
        rw [hsub]
      rw [hleft, hright]
    rw [h2, listSum_add, listSum_neg, h1]
    have h3 := listSum_powerset_delta0_gen (fun S => f (a :: S)) t ht
    omega

theorem listSum_powerset_delta0 (m : Int) {U : List Nat} (hU : IsStrict U) :
    listSum (powerset U) (H.delta0 m) = H.mu0 m U :=
  listSum_powerset_delta0_gen (H.mu0 m) U hU

/-- **Single-Pair Centered Transform Identity** (proved by pure induction on `|I| + |J|`!):
    For ANY `f : List Nat → Int` and ANY strictly increasing `I, J`,
      `∑_{A ⊆ I} ∑_{B ⊆ J} ∑_{K ⊆ A ∩ B} (m-1)^(|A∩B|-|K|) (m-2)^|K| f((A △ B) ∪ K) = m^|I∩J| ∑_{S ⊆ I∪J} f S`. -/
theorem pair_centered_transform_gen (m : Int) :
    ∀ (k : Nat) (I J : List Nat) (f : List Nat → Int),
      I.length + J.length ≤ k → IsStrict I → IsStrict J →
      listSum (powerset I) (fun A => listSum (powerset J) (fun B =>
        listSum (powerset (sInter A B)) (fun K =>
          (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A B) K)))) =
      m ^ (sInter I J).length * listSum (powerset (sUnion I J)) f := by
  intro k
  induction k with
  | zero =>
    intro I J f hlen _ _
    have hI : I = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hJ : J = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hI; subst hJ
    simp [powerset, listSum, sInter, sSymDiff, sDiff, sUnion]
  | succ k ih =>
    intro I J f hlen hI hJ
    -- Helper: splitting `x` strictly smaller than every element of `A` and `B`
    have sInter_cons_not_mem_l : ∀ {x : Nat} {A B : List Nat}, x ∉ B → sInter (x :: A) B = sInter A B := by
      intro x A B hx
      simp only [sInter, List.filter_cons, contains_eq_false_of_not_mem hx]; rfl
    have sInter_cons_not_mem_r : ∀ {x : Nat} {A B : List Nat}, x ∉ A → sInter A (x :: B) = sInter A B := by
      intro x A B hx
      have h1 : ∀ y ∈ A, (x :: B).contains y = B.contains y := by
        intro y hy
        have hne : y ≠ x := fun h => hx (h ▸ hy)
        cases hc : B.contains y
        · cases hc2 : (x :: B).contains y
          · rfl
          · have hm := List.contains_iff_mem.mp hc2
            cases List.mem_cons.mp hm with
            | inl h => exact False.elim (hne h)
            | inr hb => rw [List.contains_iff_mem.mpr hb] at hc; cases hc
        · exact List.contains_iff_mem.mpr (List.mem_cons_of_mem x (List.contains_iff_mem.mp hc))
      unfold sInter
      exact List.filter_congr (fun y hy => h1 y hy)
    have sInter_cons_cons : ∀ {x : Nat} {A B : List Nat}, IsStrict (x :: A) → IsStrict (x :: B) →
        sInter (x :: A) (x :: B) = x :: sInter A B := by
      intro x A B hA hB
      apply isStrict_ext (isStrict_sInter hA) (isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hA y (mem_sInter.mp hy).1, isStrict_sInter (isStrict_tail hA)⟩)
      intro y; rw [mem_sInter, List.mem_cons, List.mem_cons, List.mem_cons, mem_sInter]
      constructor
      · intro ⟨h1, h2⟩
        rcases h1 with rfl | ha
        · exact Or.inl rfl
        · rcases h2 with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr ⟨ha, hb⟩
      · intro h
        rcases h with rfl | ⟨ha, hb⟩
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr ha, Or.inr hb⟩
    have union_symdiff_cons_l : ∀ {x : Nat} {A B K : List Nat},
        IsStrict (x :: A) → IsStrict B → (∀ y ∈ B, x < y) → (∀ y ∈ K, y ∈ sInter A B) → IsStrict K →
        sUnion (sSymDiff (x :: A) B) K = x :: sUnion (sSymDiff A B) K := by
      intro x A B K hA hB hxB hK hKs
      have hAB_lt : ∀ y ∈ sUnion (sSymDiff A B) K, x < y := by
        intro y hy
        rcases mem_sUnion.mp hy with hsd | hKm
        · rcases mem_sSymDiff.mp hsd with ⟨ha, _⟩ | ⟨hb, _⟩
          · exact isStrict_head_lt hA y ha
          · exact hxB y hb
        · exact isStrict_head_lt hA y (mem_sInter.mp (hK y hKm)).1
      apply isStrict_ext (isStrict_sUnion hKs) (isStrict_cons_iff.mpr ⟨hAB_lt, isStrict_sUnion hKs⟩)
      intro y
      simp only [mem_sUnion, mem_sSymDiff, List.mem_cons]
      have hx_not_B : x ∉ B := fun h => Nat.lt_irrefl x (hxB x h)
      have hx_not_A : x ∉ A := isStrict_head_not_mem hA
      constructor
      · intro h
        rcases h with (⟨rfl | ha, hnb⟩ | ⟨hb, hna⟩) | hk
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl ⟨ha, hnb⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hb, fun h => hna (Or.inr h)⟩))
        · exact Or.inr (Or.inr hk)
      · intro h
        rcases h with rfl | (⟨ha, hnb⟩ | ⟨hb, hna⟩) | hk
        · exact Or.inl (Or.inl ⟨Or.inl rfl, hx_not_B⟩)
        · exact Or.inl (Or.inl ⟨Or.inr ha, hnb⟩)
        · have hne : y ≠ x := Nat.ne_of_gt (hxB y hb)
          exact Or.inl (Or.inr ⟨hb, fun hm => by cases hm with | inl he => exact hne he | inr ha => exact hna ha⟩)
        · exact Or.inr hk
    have union_symdiff_cons_r : ∀ {x : Nat} {A B K : List Nat},
        IsStrict A → IsStrict (x :: B) → (∀ y ∈ A, x < y) → (∀ y ∈ K, y ∈ sInter A B) → IsStrict K →
        sUnion (sSymDiff A (x :: B)) K = x :: sUnion (sSymDiff A B) K := by
      intro x A B K hA hB hxA hK hKs
      rw [sSymDiff_comm hA hB, sSymDiff_comm hA (isStrict_tail hB)]
      exact union_symdiff_cons_l hB hA hxA (fun y hy => by rw [sInter_comm (isStrict_tail hB) hA]; exact hK y hy) hKs
    have union_symdiff_both_noK : ∀ {x : Nat} {A B K : List Nat},
        IsStrict (x :: A) → IsStrict (x :: B) → (∀ y ∈ K, y ∈ sInter A B) → IsStrict K →
        sUnion (sSymDiff (x :: A) (x :: B)) K = sUnion (sSymDiff A B) K := by
      intro x A B K hA hB hK hKs
      apply isStrict_ext (isStrict_sUnion hKs) (isStrict_sUnion hKs)
      intro y; rw [mem_sUnion, mem_sSymDiff, mem_sUnion, mem_sSymDiff, List.mem_cons, List.mem_cons]
      constructor
      · intro h
        rcases h with (⟨rfl | ha, hnb⟩ | ⟨rfl | hb, hna⟩) | hk
        · exact False.elim (hnb (Or.inl rfl))
        · exact Or.inl (Or.inl ⟨ha, fun h => hnb (Or.inr h)⟩)
        · exact False.elim (hna (Or.inl rfl))
        · exact Or.inl (Or.inr ⟨hb, fun h => hna (Or.inr h)⟩)
        · exact Or.inr hk
      · intro h
        rcases h with (⟨ha, hnb⟩ | ⟨hb, hna⟩) | hk
        · have hne : y ≠ x := Nat.ne_of_gt (isStrict_head_lt hA y ha)
          exact Or.inl (Or.inl ⟨Or.inr ha, fun hm => hm.elim hne hnb⟩)
        · have hne : y ≠ x := Nat.ne_of_gt (isStrict_head_lt hB y hb)
          exact Or.inl (Or.inr ⟨Or.inr hb, fun hm => hm.elim hne hna⟩)
        · exact Or.inr hk
    have union_symdiff_both_withK : ∀ {x : Nat} {A B K : List Nat},
        IsStrict (x :: A) → IsStrict (x :: B) → (∀ y ∈ K, y ∈ sInter A B) → IsStrict K →
        sUnion (sSymDiff (x :: A) (x :: B)) (x :: K) = x :: sUnion (sSymDiff A B) K := by
      intro x A B K hA hB hK hKs
      have hltK : ∀ y ∈ K, x < y := fun y hy => isStrict_head_lt hA y (mem_sInter.mp (hK y hy)).1
      have hxKs : IsStrict (x :: K) := isStrict_cons_iff.mpr ⟨hltK, hKs⟩
      have hAB_lt : ∀ y ∈ sUnion (sSymDiff A B) K, x < y := by
        intro y hy
        rcases mem_sUnion.mp hy with hsd | hKm
        · rcases mem_sSymDiff.mp hsd with ⟨ha, _⟩ | ⟨hb, _⟩
          · exact isStrict_head_lt hA y ha
          · exact isStrict_head_lt hB y hb
        · exact hltK y hKm
      apply isStrict_ext (isStrict_sUnion hxKs) (isStrict_cons_iff.mpr ⟨hAB_lt, isStrict_sUnion hKs⟩)
      intro y
      simp only [mem_sUnion, mem_sSymDiff, List.mem_cons]
      constructor
      · intro h
        rcases h with (⟨rfl | ha, hnb⟩ | ⟨rfl | hb, hna⟩) | (rfl | hk)
        · exact False.elim (hnb (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inl ⟨ha, fun hb => hnb (Or.inr hb)⟩))
        · exact False.elim (hna (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr ⟨hb, fun ha => hna (Or.inr ha)⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hk)
      · intro h
        rcases h with rfl | (⟨ha, hnb⟩ | ⟨hb, hna⟩) | hk
        · exact Or.inr (Or.inl rfl)
        · have hne : y ≠ x := Nat.ne_of_gt (isStrict_head_lt hA y ha)
          exact Or.inl (Or.inl ⟨Or.inr ha, fun hm => hm.elim hne hnb⟩)
        · have hne : y ≠ x := Nat.ne_of_gt (isStrict_head_lt hB y hb)
          exact Or.inl (Or.inr ⟨Or.inr hb, fun hm => hm.elim hne hna⟩)
        · exact Or.inr (Or.inr hk)
    cases I with
    | nil =>
      cases J with
      | nil => simp [powerset, listSum, sInter, sSymDiff, sDiff, sUnion]
      | cons b J' =>
        -- `I = []`, `J = b :: J'`
        simp only [powerset, listSum_append, listSum_map, listSum_cons, listSum_nil, Int.add_zero]
        have hsimp : ∀ B ∈ powerset (b :: J'),
            sInter [] B = [] ∧ sSymDiff [] B = B := by
          intro B hB
          have hBs := ((mem_powerset_iff hJ).mp hB).1
          exact ⟨rfl, isStrict_ext (isStrict_sSymDiff hBs) hBs (fun x => by rw [mem_sSymDiff]; simp)⟩
        have hL : listSum (powerset (b :: J')) (fun B =>
            listSum (powerset (sInter [] B)) (fun K =>
              (m - 1) ^ ((sInter [] B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff [] B) K))) =
            listSum (powerset (b :: J')) f := by
          apply listSum_congr; intro B hB
          have ⟨hi0, hsd⟩ := hsimp B hB
          have hBs := ((mem_powerset_iff hJ).mp hB).1
          rw [hi0, hsd]; simp [powerset, listSum, sUnion_nil_right hBs]
        have hR : m ^ (sInter [] (b :: J')).length * listSum (powerset (sUnion [] (b :: J'))) f =
            listSum (powerset (b :: J')) f := by
          simp [sInter, sUnion]
        simpa [powerset, listSum_append, listSum_map] using hL.trans hR.symm
    | cons a I' =>
      cases J with
      | nil =>
        have hsimp : ∀ A ∈ powerset (a :: I'),
            sInter A [] = [] ∧ sSymDiff A [] = A := by
          intro A hA
          have hAs := ((mem_powerset_iff hI).mp hA).1
          refine ⟨isStrict_ext (isStrict_sInter hAs) isStrict_nil (fun x => by rw [mem_sInter]; simp), ?_⟩
          exact isStrict_ext (isStrict_sSymDiff isStrict_nil) hAs (fun x => by rw [mem_sSymDiff]; simp)
        have hL : listSum (powerset (a :: I')) (fun A =>
            listSum (powerset []) (fun B =>
              listSum (powerset (sInter A B)) (fun K =>
                (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A B) K)))) =
            listSum (powerset (a :: I')) f := by
          apply listSum_congr; intro A hA
          have ⟨hi0, hsd⟩ := hsimp A hA
          have hAs := ((mem_powerset_iff hI).mp hA).1
          simp only [powerset, listSum_cons, listSum_nil, Int.add_zero]
          rw [hi0, hsd]; simp [powerset, listSum, sUnion_nil_right hAs]
        have hR : m ^ (sInter (a :: I') []).length * listSum (powerset (sUnion (a :: I') [])) f =
            listSum (powerset (a :: I')) f := by
          have hi0 : sInter (a :: I') [] = [] := isStrict_ext (isStrict_sInter hI) isStrict_nil (fun x => by rw [mem_sInter]; simp)
          rw [hi0, sUnion_nil_right hI]; simp
        exact hL.trans hR.symm
      | cons b J' =>
        by_cases hab : a < b
        · -- `a < b`: `a ∉ b :: J'`, peel `a` off `I`!
          have haJ : ∀ y ∈ b :: J', a < y := fun y hy => by
            cases List.mem_cons.mp hy with
            | inl h => subst h; exact hab
            | inr hm => exact Nat.lt_trans hab (isStrict_head_lt hJ y hm)
          have ha_not_J : a ∉ b :: J' := fun h => Nat.lt_irrefl a (haJ a h)
          have hsu : sUnion (a :: I') (b :: J') = a :: sUnion I' (b :: J') := by
            change sInsert a (sUnion I' (b :: J')) = a :: sUnion I' (b :: J')
            apply sInsert_of_head_lt; intro y hy
            rcases mem_sUnion.mp hy with h1 | h2
            · exact isStrict_head_lt hI y h1
            · exact haJ y h2
          have hsi : sInter (a :: I') (b :: J') = sInter I' (b :: J') := sInter_cons_not_mem_l ha_not_J
          simp only [powerset, listSum_append, listSum_map]
          have h1 := ih I' (b :: J') f (by simp only [List.length_cons] at hlen ⊢; omega) (isStrict_tail hI) hJ
          have h2 := ih I' (b :: J') (fun S => f (a :: S)) (by simp only [List.length_cons] at hlen ⊢; omega) (isStrict_tail hI) hJ
          have hmap : listSum (powerset I') (fun A => listSum (powerset (b :: J')) (fun B =>
              listSum (powerset (sInter (a :: A) B)) (fun K =>
                (m - 1) ^ ((sInter (a :: A) B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff (a :: A) B) K)))) =
              listSum (powerset I') (fun A => listSum (powerset (b :: J')) (fun B =>
                listSum (powerset (sInter A B)) (fun K =>
                  (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (a :: sUnion (sSymDiff A B) K)))) := by
            apply listSum_congr; intro A hA
            have ⟨hAs, hAsub⟩ := (mem_powerset_iff (isStrict_tail hI)).mp hA
            have haA : IsStrict (a :: A) := isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hI y (hAsub y hy), hAs⟩
            apply listSum_congr; intro B hB
            have ⟨hBs, hBsub⟩ := (mem_powerset_iff hJ).mp hB
            have haB_lt : ∀ y ∈ B, a < y := fun y hy => haJ y (hBsub y hy)
            have ha_not_B : a ∉ B := fun hm => ha_not_J (hBsub a hm)
            rw [sInter_cons_not_mem_l ha_not_B]
            apply listSum_congr; intro K hK
            have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hAs)).mp hK
            rw [union_symdiff_cons_l haA hBs haB_lt hKsub hKs]
          -- Note `powerset (a :: I')` unfolded on LHS AND `powerset (b :: J')` ALSO got unfolded by `simp only [powerset]`!
          -- Better: avoid unfolding `powerset (b :: J')` by rewriting ONLY `powerset (a :: I')`!
          have hrew : listSum (powerset (a :: I')) (fun A => listSum (powerset (b :: J')) (fun B =>
              listSum (powerset (sInter A B)) (fun K =>
                (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A B) K)))) =
              m ^ (sInter (a :: I') (b :: J')).length * listSum (powerset (sUnion (a :: I') (b :: J'))) f := by
            rw [show powerset (a :: I') = powerset I' ++ (powerset I').map (a :: ·) from rfl,
                listSum_append, listSum_map, h1, hmap, h2, hsu, hsi,
                show powerset (a :: sUnion I' (b :: J')) = powerset (sUnion I' (b :: J')) ++ (powerset (sUnion I' (b :: J'))).map (a :: ·) from rfl,
                listSum_append, listSum_map, Int.mul_add]
          simpa [powerset, listSum_append, listSum_map] using hrew
        · by_cases hba : b < a
          · -- `b < a`: symmetric! Peel `b` off `J`!
            have hbI : ∀ y ∈ a :: I', b < y := fun y hy => by
              cases List.mem_cons.mp hy with
              | inl h => subst h; exact hba
              | inr hm => exact Nat.lt_trans hba (isStrict_head_lt hI y hm)
            have hb_not_I : b ∉ a :: I' := fun h => Nat.lt_irrefl b (hbI b h)
            have hsu : sUnion (a :: I') (b :: J') = b :: sUnion (a :: I') J' := by
              rw [sUnion_comm hI hJ, sUnion_comm hI (isStrict_tail hJ)]
              change sInsert b (sUnion J' (a :: I')) = b :: sUnion J' (a :: I')
              apply sInsert_of_head_lt; intro y hy
              rcases mem_sUnion.mp hy with h1 | h2
              · exact isStrict_head_lt hJ y h1
              · exact hbI y h2
            have hsi : sInter (a :: I') (b :: J') = sInter (a :: I') J' := sInter_cons_not_mem_r hb_not_I
            have h1 := ih (a :: I') J' f (by simp only [List.length_cons] at hlen ⊢; omega) hI (isStrict_tail hJ)
            have h2 := ih (a :: I') J' (fun S => f (b :: S)) (by simp only [List.length_cons] at hlen ⊢; omega) hI (isStrict_tail hJ)
            have hmap : listSum (powerset (a :: I')) (fun A => listSum (powerset J') (fun B =>
                listSum (powerset (sInter A (b :: B))) (fun K =>
                  (m - 1) ^ ((sInter A (b :: B)).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A (b :: B)) K)))) =
                listSum (powerset (a :: I')) (fun A => listSum (powerset J') (fun B =>
                  listSum (powerset (sInter A B)) (fun K =>
                    (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (b :: sUnion (sSymDiff A B) K)))) := by
              apply listSum_congr; intro A hA
              have ⟨hAs, hAsub⟩ := (mem_powerset_iff hI).mp hA
              have hbA_lt : ∀ y ∈ A, b < y := fun y hy => hbI y (hAsub y hy)
              have hb_not_A : b ∉ A := fun hm => hb_not_I (hAsub b hm)
              apply listSum_congr; intro B hB
              have ⟨hBs, hBsub⟩ := (mem_powerset_iff (isStrict_tail hJ)).mp hB
              have hbB : IsStrict (b :: B) := isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hJ y (hBsub y hy), hBs⟩
              rw [sInter_cons_not_mem_r hb_not_A]
              apply listSum_congr; intro K hK
              have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hAs)).mp hK
              rw [union_symdiff_cons_r hAs hbB hbA_lt hKsub hKs]
            have hsplitJ : listSum (powerset (a :: I')) (fun A => listSum (powerset (b :: J')) (fun B =>
                listSum (powerset (sInter A B)) (fun K =>
                  (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A B) K)))) =
                listSum (powerset (a :: I')) (fun A => listSum (powerset J') (fun B =>
                  listSum (powerset (sInter A B)) (fun K =>
                    (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A B) K)))) +
                listSum (powerset (a :: I')) (fun A => listSum (powerset J') (fun B =>
                  listSum (powerset (sInter A (b :: B))) (fun K =>
                    (m - 1) ^ ((sInter A (b :: B)).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A (b :: B)) K)))) := by
              rw [← listSum_add]
              apply listSum_congr; intro A _
              rw [show powerset (b :: J') = powerset J' ++ (powerset J').map (b :: ·) from rfl,
                  listSum_append, listSum_map]
            rw [hsplitJ, h1, hmap, h2, hsu, hsi,
                show powerset (b :: sUnion (a :: I') J') = powerset (sUnion (a :: I') J') ++ (powerset (sUnion (a :: I') J')).map (b :: ·) from rfl,
                listSum_append, listSum_map, Int.mul_add]
          · -- `a = b`: `a ∈ I ∩ J`! The exact `1 + (m - 1) = m` and `1 + 1 + (m - 2) = m` miracle!
            have heq : a = b := by omega
            subst heq
            have hsu : sUnion (a :: I') (a :: J') = a :: sUnion I' J' := by
              apply isStrict_ext (isStrict_sUnion hJ)
                (isStrict_cons_iff.mpr ⟨fun y hy => match mem_sUnion.mp hy with
                  | Or.inl h => isStrict_head_lt hI y h | Or.inr h => isStrict_head_lt hJ y h,
                  isStrict_sUnion (isStrict_tail hJ)⟩)
              intro y; rw [mem_sUnion, List.mem_cons, List.mem_cons, List.mem_cons, mem_sUnion]
              constructor
              · intro h
                rcases h with (rfl | hi) | (rfl | hj)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hi)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hj)
              · intro h
                rcases h with rfl | (hi | hj)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr hi)
                · exact Or.inr (Or.inr hj)
            have hsi : sInter (a :: I') (a :: J') = a :: sInter I' J' := sInter_cons_cons hI hJ
            have h00 := ih I' J' f (by simp at hlen; omega) (isStrict_tail hI) (isStrict_tail hJ)
            have h01 := ih I' J' (fun S => f (a :: S)) (by simp at hlen; omega) (isStrict_tail hI) (isStrict_tail hJ)
            -- Split LHS into 4 blocks `(0,0), (0,1), (1,0), (1,1)`!
            let term (A B : List Nat) : Int :=
              listSum (powerset (sInter A B)) (fun K =>
                (m - 1) ^ ((sInter A B).length - K.length) * (m - 2) ^ K.length * f (sUnion (sSymDiff A B) K))
            have hsplit4 : listSum (powerset (a :: I')) (fun A => listSum (powerset (a :: J')) (term A)) =
                listSum (powerset I') (fun A => listSum (powerset J') (term A)) +
                listSum (powerset I') (fun A => listSum (powerset J') (fun B => term A (a :: B))) +
                listSum (powerset I') (fun A => listSum (powerset J') (fun B => term (a :: A) B)) +
                listSum (powerset I') (fun A => listSum (powerset J') (fun B => term (a :: A) (a :: B))) := by
              rw [show powerset (a :: I') = powerset I' ++ (powerset I').map (a :: ·) from rfl,
                  listSum_append, listSum_map]
              have hL1 : listSum (powerset I') (fun A => listSum (powerset (a :: J')) (term A)) =
                  listSum (powerset I') (fun A => listSum (powerset J') (term A)) +
                  listSum (powerset I') (fun A => listSum (powerset J') (fun B => term A (a :: B))) := by
                rw [← listSum_add]; apply listSum_congr; intro A _
                rw [show powerset (a :: J') = powerset J' ++ (powerset J').map (a :: ·) from rfl, listSum_append, listSum_map]
              have hL2 : listSum (powerset I') (fun A => listSum (powerset (a :: J')) (term (a :: A))) =
                  listSum (powerset I') (fun A => listSum (powerset J') (fun B => term (a :: A) B)) +
                  listSum (powerset I') (fun A => listSum (powerset J') (fun B => term (a :: A) (a :: B))) := by
                rw [← listSum_add]; apply listSum_congr; intro A _
                rw [show powerset (a :: J') = powerset J' ++ (powerset J').map (a :: ·) from rfl, listSum_append, listSum_map]
              rw [hL1, hL2]; omega
            have hb01 : listSum (powerset I') (fun A => listSum (powerset J') (fun B => term A (a :: B))) =
                m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) (fun S => f (a :: S)) := by
              rw [← h01]; apply listSum_congr; intro A hA
              have ⟨hAs, hAsub⟩ := (mem_powerset_iff (isStrict_tail hI)).mp hA
              have haA_lt : ∀ y ∈ A, a < y := fun y hy => isStrict_head_lt hI y (hAsub y hy)
              have ha_not_A : a ∉ A := fun hm => Nat.lt_irrefl a (haA_lt a hm)
              apply listSum_congr; intro B hB
              have ⟨hBs, hBsub⟩ := (mem_powerset_iff (isStrict_tail hJ)).mp hB
              have haB : IsStrict (a :: B) := isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hJ y (hBsub y hy), hBs⟩
              dsimp only [term]; rw [sInter_cons_not_mem_r ha_not_A]
              apply listSum_congr; intro K hK
              have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hAs)).mp hK
              rw [union_symdiff_cons_r hAs haB haA_lt hKsub hKs]
            have hb10 : listSum (powerset I') (fun A => listSum (powerset J') (fun B => term (a :: A) B)) =
                m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) (fun S => f (a :: S)) := by
              rw [← h01]; apply listSum_congr; intro A hA
              have ⟨hAs, hAsub⟩ := (mem_powerset_iff (isStrict_tail hI)).mp hA
              have haA : IsStrict (a :: A) := isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hI y (hAsub y hy), hAs⟩
              apply listSum_congr; intro B hB
              have ⟨hBs, hBsub⟩ := (mem_powerset_iff (isStrict_tail hJ)).mp hB
              have haB_lt : ∀ y ∈ B, a < y := fun y hy => isStrict_head_lt hJ y (hBsub y hy)
              have ha_not_B : a ∉ B := fun hm => Nat.lt_irrefl a (haB_lt a hm)
              dsimp only [term]; rw [sInter_cons_not_mem_l ha_not_B]
              apply listSum_congr; intro K hK
              have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hAs)).mp hK
              rw [union_symdiff_cons_l haA hBs haB_lt hKsub hKs]
            have hb11 : listSum (powerset I') (fun A => listSum (powerset J') (fun B => term (a :: A) (a :: B))) =
                (m - 1) * (m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) f) +
                (m - 2) * (m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) (fun S => f (a :: S))) := by
              rw [← h00, ← h01, ← listSum_mul_left, ← listSum_mul_left, ← listSum_add]
              apply listSum_congr; intro A hA
              have ⟨hAs, hAsub⟩ := (mem_powerset_iff (isStrict_tail hI)).mp hA
              have haA : IsStrict (a :: A) := isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hI y (hAsub y hy), hAs⟩
              rw [← listSum_mul_left, ← listSum_mul_left, ← listSum_add]
              apply listSum_congr; intro B hB
              have ⟨hBs, hBsub⟩ := (mem_powerset_iff (isStrict_tail hJ)).mp hB
              have haB : IsStrict (a :: B) := isStrict_cons_iff.mpr ⟨fun y hy => isStrict_head_lt hJ y (hBsub y hy), hBs⟩
              dsimp only [term]
              rw [sInter_cons_cons haA haB,
                  show powerset (a :: sInter A B) = powerset (sInter A B) ++ (powerset (sInter A B)).map (a :: ·) from rfl,
                  listSum_append, listSum_map, ← listSum_mul_left, ← listSum_mul_left]
              congr 1
              · apply listSum_congr; intro K hK
                have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hAs)).mp hK
                have hKle : K.length ≤ (sInter A B).length := length_le_of_subset hKs (isStrict_sInter hAs) hKsub
                have hsub : (a :: sInter A B).length - K.length = ((sInter A B).length - K.length) + 1 := by simp; omega
                rw [hsub, Int.pow_succ, union_symdiff_both_noK haA haB hKsub hKs]; ac_rfl
              · apply listSum_congr; intro K hK
                have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hAs)).mp hK
                have hsub : (a :: sInter A B).length - (a :: K).length = (sInter A B).length - K.length := by simp
                rw [hsub, List.length_cons, Int.pow_succ, union_symdiff_both_withK haA haB hKsub hKs]; ac_rfl
            change listSum (powerset (a :: I')) (fun A => listSum (powerset (a :: J')) (term A)) = _
            rw [hsplit4, h00, hb01, hb10, hb11, hsu, hsi, List.length_cons, Int.pow_succ,
                show powerset (a :: sUnion I' J') = powerset (sUnion I' J') ++ (powerset (sUnion I' J')).map (a :: ·) from rfl,
                listSum_append, listSum_map]
            let S0 := m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) f
            let S1 := m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) (fun S => f (a :: S))
            change S0 + S1 + S1 + ((m - 1) * S0 + (m - 2) * S1) =
                   m ^ (sInter I' J').length * m * (listSum (powerset (sUnion I' J')) f + listSum (powerset (sUnion I' J')) (fun S => f (a :: S)))
            have hR : m ^ (sInter I' J').length * m * (listSum (powerset (sUnion I' J')) f + listSum (powerset (sUnion I' J')) (fun S => f (a :: S))) =
                m * S0 + m * S1 := by
              dsimp only [S0, S1]; rw [Int.mul_add]
              have p1 : m ^ (sInter I' J').length * m * listSum (powerset (sUnion I' J')) f =
                        m * (m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) f) := by ac_rfl
              have p2 : m ^ (sInter I' J').length * m * listSum (powerset (sUnion I' J')) (fun S => f (a :: S)) =
                        m * (m ^ (sInter I' J').length * listSum (powerset (sUnion I' J')) (fun S => f (a :: S))) := by ac_rfl
              rw [p1, p2]
            rw [hR, Int.sub_mul, Int.sub_mul, Int.one_mul]
            have h2s : 2 * S1 = S1 + S1 := by
              have : (2 : Int) = 1 + 1 := rfl; rw [this, Int.add_mul, Int.one_mul]
            omega

/-- **Exact Pure-Integer Change-of-Basis Theorem (`quadLr_eq_centered`)**:
    With `u_A = ∑_{I ⊇ A} m^{r - |I|} v_I`,
      `m^{2r} · quadLr N r (muCrit H m) v = m^{2r} · ∑_{A, B ∈ allRows N r} u_A u_B M_0(A, B)`. -/
theorem quadLr_eq_centered (m : Int) (v : List Nat → Int) :
    let u : List Nat → Int := fun A =>
      listSum (allRows N r) (fun I => if sSubset A I then m ^ (r - I.length) * v I else 0)
    m ^ (2 * r) * quadLr N r (H.muCrit m) v =
    m ^ (2 * r) * listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.M0 m A B)) := by
  intro u
  let w : List Nat → Int := fun I => m ^ (r - I.length) * v I
  -- Step 1: LHS = `m^(2r) * ∑_{I, J} w I * w J * m^|I∩J| * mu0 (I ∪ J)`
  have hL : m ^ (2 * r) * quadLr N r (H.muCrit m) v =
      m ^ (2 * r) * listSum (allRows N r) (fun I => listSum (allRows N r) (fun J =>
        w I * w J * (m ^ (sInter I J).length * H.mu0 m (sUnion I J)))) := by
    unfold quadLr
    rw [← listSum_mul_left, ← listSum_mul_left]
    apply listSum_congr; intro I hI
    have ⟨hIv, hIl⟩ := mem_allRows_iff.mp hI
    rw [← listSum_mul_left, ← listSum_mul_left]
    apply listSum_congr; intro J hJ
    have ⟨hJv, hJl⟩ := mem_allRows_iff.mp hJ
    have hulen : (sUnion I J).length ≤ 2 * r := by
      have := length_sUnion_le hIv.1 hJv.1; omega
    have hsumlen : (r - I.length) + (r - J.length) + (sInter I J).length + (sUnion I J).length = 2 * r := by
      have := length_sUnion_add_sInter hIv.1 hJv.1; omega
    calc m ^ (2 * r) * (v I * v J * H.muCrit m (sUnion I J))
        = (m ^ ((r - I.length) + (r - J.length) + (sInter I J).length) * m ^ (sUnion I J).length) *
          (v I * v J * H.muCrit m (sUnion I J)) := by rw [← Int.pow_add, hsumlen]
      _ = m ^ ((r - I.length) + (r - J.length) + (sInter I J).length) * v I * v J *
          (m ^ (sUnion I J).length * H.muCrit m (sUnion I J)) := by ac_rfl
      _ = m ^ ((r - I.length) + (r - J.length) + (sInter I J).length) * v I * v J *
          (m ^ (2 * r) * H.mu0 m (sUnion I J)) := by rw [H.pow_mul_muCrit_eq hulen]
      _ = m ^ (2 * r) * ((m ^ (r - I.length) * v I) * (m ^ (r - J.length) * v J) *
          (m ^ (sInter I J).length * H.mu0 m (sUnion I J))) := by
            rw [Int.pow_add, Int.pow_add]; ac_rfl
  -- Step 2: `∑_{I, J} w I * w J * m^|I∩J| * mu0 (I ∪ J) = ∑_{A, B} u A * u B * M0 A B`!
  have hMid : listSum (allRows N r) (fun I => listSum (allRows N r) (fun J =>
        w I * w J * (m ^ (sInter I J).length * H.mu0 m (sUnion I J)))) =
      listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.M0 m A B)) := by
    have hpair : ∀ I ∈ allRows N r, ∀ J ∈ allRows N r,
        m ^ (sInter I J).length * H.mu0 m (sUnion I J) =
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          if sSubset A I && sSubset B J then H.M0 m A B else 0)) := by
      intro I hI J hJ
      have ⟨hIv, hIl⟩ := mem_allRows_iff.mp hI
      have ⟨hJv, hJl⟩ := mem_allRows_iff.mp hJ
      rw [← H.listSum_powerset_delta0 m (isStrict_sUnion hJv.1),
          ← pair_centered_transform_gen m (I.length + J.length) I J (H.delta0 m) (Nat.le_refl _) hIv.1 hJv.1]
      -- Convert `powerset I` to `allRows N r` filtered by `sSubset A I`!
      have hsub_all : ∀ {X : List Nat} (hX : ValidSub N X) (hXl : X.length ≤ r) (g : List Nat → Int),
          listSum (powerset X) g = listSum (allRows N r) (fun A => if sSubset A X then g A else 0) := by
        intro X hX hXl g
        rw [← listSum_filter_eq]
        exact listSum_perm_of_nodup (nodup_powerset hX.1) ((nodup_allRows N r).filter _) (fun A => by
          rw [mem_powerset_iff hX.1, List.mem_filter, mem_allRows_iff, sSubset_iff]
          exact ⟨fun ⟨hAs, hAX⟩ => ⟨⟨⟨hAs, fun z hz => hX.2 z (hAX z hz)⟩,
                    Nat.le_trans (length_le_of_subset hAs hX.1 hAX) hXl⟩, hAX⟩,
                 fun ⟨⟨⟨hAs, _⟩, _⟩, hAX⟩ => ⟨hAs, hAX⟩⟩) g
      rw [hsub_all hIv hIl]
      apply listSum_congr; intro A _
      by_cases hAI : sSubset A I = true
      · rw [ite_eq_left hAI, hsub_all hJv hJl]
        apply listSum_congr; intro B _
        by_cases hBJ : sSubset B J = true
        · rw [ite_eq_left hBJ, hAI, hBJ]; rfl
        · have hf : sSubset B J = false := by cases hb : sSubset B J with | false => rfl | true => exact False.elim (hBJ hb)
          rw [ite_eq_right hBJ, hAI, hf]; simp
      · have hf : sSubset A I = false := by cases ha : sSubset A I with | false => rfl | true => exact False.elim (hAI ha)
        rw [ite_eq_right hAI]; symm
        exact listSum_eq_zero (fun B _ => by rw [hf]; simp)
    -- Now swap the 4-fold sum `(I, J, A, B) ↔ (A, B, I, J)`!
    have hstep1 : listSum (allRows N r) (fun I => listSum (allRows N r) (fun J =>
        w I * w J * (m ^ (sInter I J).length * H.mu0 m (sUnion I J)))) =
      listSum (allRows N r) (fun I => listSum (allRows N r) (fun J =>
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B)))) := by
      apply listSum_congr; intro I hI
      apply listSum_congr; intro J hJ
      rw [hpair I hI J hJ, ← listSum_mul_left]
      apply listSum_congr; intro A _
      rw [← listSum_mul_left]
      apply listSum_congr; intro B _
      cases sSubset A I <;> cases sSubset B J <;> simp
    rw [hstep1]
    -- Swap `(J, A)` then `(I, A)` then `(J, B)` then `(I, B)`!
    have sw1 : ∀ I ∈ allRows N r,
        listSum (allRows N r) (fun J => listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B))) =
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun J => listSum (allRows N r) (fun B =>
          (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B))) :=
      fun I _ => listSum_swap _ _ _
    rw [listSum_congr sw1, listSum_swap]
    apply listSum_congr; intro A _
    have sw2 : ∀ I ∈ allRows N r,
        listSum (allRows N r) (fun J => listSum (allRows N r) (fun B =>
          (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B)) =
        listSum (allRows N r) (fun B => listSum (allRows N r) (fun J =>
          (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B)) :=
      fun I _ => listSum_swap _ _ _
    rw [listSum_congr sw2, listSum_swap]
    apply listSum_congr; intro B _
    have hfac : ∀ I ∈ allRows N r,
        listSum (allRows N r) (fun J => (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B) =
        (if sSubset A I then w I else 0) * (u B * H.M0 m A B) := by
      intro I _
      have h1 : ∀ J ∈ allRows N r,
          (if sSubset A I then w I else 0) * (if sSubset B J then w J else 0) * H.M0 m A B =
          (if sSubset A I then w I else 0) * ((if sSubset B J then w J else 0) * H.M0 m A B) :=
        fun _ _ => Int.mul_assoc _ _ _
      rw [listSum_congr h1, listSum_mul_left, listSum_mul_right]
    rw [listSum_congr hfac, listSum_mul_right]; dsimp only [u, w]; ac_rfl
  rw [hL, hMid]

/-! ## Section 4. `Q_1` Vertex-Completion Square, Isolated-Vertex Vanishing, & Zeroing of `|A| ≤ 1` -/

/-- Coefficient of row `A` in the `z`-th vertex-completion square `Q_1`. -/
def coeffQ1 (m : Int) (z : Nat) (A : List Nat) : Int :=
  if A = [z] then m - 1
  else if A.length = r ∧ !A.contains z ∧ H.isEdge (sInsert z A) then -1
  else 0

/-- Single vertex-completion Sum-of-Squares form `Q_1(u)`. -/
def quadQ1 (m : Int) (u : List Nat → Int) : Int :=
  listSum (List.range N) (fun z =>
    (listSum (allRows N r) (fun A => u A * H.coeffQ1 m z A)) *
    (listSum (allRows N r) (fun B => u B * H.coeffQ1 m z B)))

theorem quadQ1_nonneg (m : Int) (u : List Nat → Int) : 0 ≤ H.quadQ1 m u :=
  listSum_nonneg (fun _ _ => sq_nonneg _)

/-- Bilinear kernel `Q1Mat H m A B` of `quadQ1`. -/
def Q1Mat (m : Int) (A B : List Nat) : Int :=
  listSum (List.range N) (fun z => H.coeffQ1 m z A * H.coeffQ1 m z B)

theorem Q1Mat_symm (m : Int) (A B : List Nat) : H.Q1Mat m A B = H.Q1Mat m B A :=
  listSum_congr (fun _ _ => Int.mul_comm _ _)

theorem quadQ1_eq_bilinear (m : Int) (u : List Nat → Int) :
    H.quadQ1 m u =
    listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.Q1Mat m A B)) := by
  unfold quadQ1 Q1Mat
  have h1 : ∀ z ∈ List.range N,
      (listSum (allRows N r) (fun A => u A * H.coeffQ1 m z A)) *
      (listSum (allRows N r) (fun B => u B * H.coeffQ1 m z B)) =
      listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
        u A * u B * (H.coeffQ1 m z A * H.coeffQ1 m z B))) := by
    intro z _
    rw [← listSum_mul_right]
    apply listSum_congr; intro A _
    rw [← listSum_mul_left]
    apply listSum_congr; intro B _; ac_rfl
  rw [listSum_congr h1, listSum_swap]
  apply listSum_congr; intro A _
  rw [listSum_swap]
  apply listSum_congr; intro B _
  rw [listSum_mul_left]

/-- Centered residual matrix `R_0(A, B) = M_0(A, B) - Q_1(A, B)`. -/
def R0 (m : Int) (A B : List Nat) : Int := H.M0 m A B - H.Q1Mat m A B

theorem M0_symm (m : Int) {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    H.M0 m A B = H.M0 m B A := by
  unfold M0; rw [sInter_comm hA hB, sSymDiff_comm hA hB]

theorem R0_symm (m : Int) {A B : List Nat} (hA : IsStrict A) (hB : IsStrict B) :
    H.R0 m A B = H.R0 m B A := by
  unfold R0; rw [H.M0_symm m hA hB, H.Q1Mat_symm]

/-- **Supercharged Isolated-Vertex Vanishing Lemma (`delta0_eq_zero_of_isolated`)**:
    If `S` is strictly sorted, `S.length < 2 * r ∨ hasEdge H.isEdge S = true`, `b ∈ S`, and NO
    hyperedge `E ⊆ S` contains `b`, then **`δ_0(S) = 0` IDENTICALLY**! -/
theorem delta0_eq_zero_of_isolated (m : Int) {S : List Nat} (hS : IsStrict S)
    (hSlen : S.length ≤ 2 * r) (hcond : S.length < 2 * r ∨ hasEdge H.isEdge S = true)
    {b : Nat} (hb : b ∈ S)
    (hiso : ∀ E, IsStrict E → (∀ x ∈ E, x ∈ S) → H.isEdge E = true → b ∉ E) :
    H.delta0 m S = 0 := by
  let S' := sDiff S [b]
  have hS's : IsStrict S' := isStrict_sDiff hS
  have hb_not_S' : b ∉ S' := fun h => (mem_sDiff.mp h).2 (List.mem_cons_self ..)
  have hS_eq : sInsert b S' = S := isStrict_ext (isStrict_sInsert hS's) hS (fun x => by
    rw [mem_sInsert, mem_sDiff, List.mem_singleton]
    exact ⟨fun h => h.elim (fun he => he ▸ hb) (fun h1 => h1.1),
           fun hx => if he : x = b then Or.inl he else Or.inr ⟨hx, he⟩⟩)
  have hS_len : S.length = S'.length + 1 := by
    rw [← hS_eq, sInsert_length hS's, ite_eq_right hb_not_S']
  let P2 := powerset S' ++ (powerset S').map (sInsert b)
  have hnd_map : ((powerset S').map (sInsert b)).Nodup := by
    apply nodup_map_of_inj_on (nodup_powerset hS's)
    intro T1 hT1 T2 hT2 heq
    have ⟨h1s, h1sub⟩ := (mem_powerset_iff hS's).mp hT1
    have ⟨h2s, h2sub⟩ := (mem_powerset_iff hS's).mp hT2
    have hb1 : b ∉ T1 := fun hm => hb_not_S' (h1sub b hm)
    have hb2 : b ∉ T2 := fun hm => hb_not_S' (h2sub b hm)
    apply isStrict_ext h1s h2s; intro x
    have hmem : x ∈ sInsert b T1 ↔ x ∈ sInsert b T2 := heq ▸ Iff.rfl
    rw [mem_sInsert, mem_sInsert] at hmem
    by_cases hxb : x = b
    · subst hxb; exact ⟨fun h => False.elim (hb1 h), fun h => False.elim (hb2 h)⟩
    · exact ⟨fun h => (hmem.mp (Or.inr h)).resolve_left hxb,
             fun h => (hmem.mpr (Or.inr h)).resolve_left hxb⟩
  have hnd2 : P2.Nodup := by
    dsimp only [P2]; rw [List.nodup_append]
    refine ⟨nodup_powerset hS's, hnd_map, fun A hA B hB heq => ?_⟩
    subst heq
    rcases List.mem_map.mp hB with ⟨T, _, hT⟩
    have hbA : b ∈ A := hT ▸ mem_sInsert.mpr (Or.inl rfl)
    exact hb_not_S' (((mem_powerset_iff hS's).mp hA).2 b hbA)
  have hiff : ∀ T, T ∈ powerset S ↔ T ∈ P2 := by
    intro T
    dsimp only [P2]
    rw [mem_powerset_iff hS, List.mem_append, mem_powerset_iff hS's, List.mem_map]
    constructor
    · intro ⟨hTs, hTS⟩
      by_cases hbT : b ∈ T
      · right
        let T' := sDiff T [b]
        refine ⟨T', (mem_powerset_iff hS's).mpr ⟨isStrict_sDiff hTs, fun x hx => ?_⟩, ?_⟩
        · have ⟨hxT, hne⟩ := mem_sDiff.mp hx
          exact mem_sDiff.mpr ⟨hTS x hxT, hne⟩
        · apply isStrict_ext (isStrict_sInsert (isStrict_sDiff hTs)) hTs; intro x
          rw [mem_sInsert, mem_sDiff, List.mem_singleton]
          exact ⟨fun h => h.elim (fun he => he ▸ hbT) (fun h1 => h1.1),
                 fun hx => if he : x = b then Or.inl he else Or.inr ⟨hx, he⟩⟩
      · left
        exact ⟨hTs, fun x hx => mem_sDiff.mpr ⟨hTS x hx, fun hm => hbT (List.mem_singleton.mp hm ▸ hx)⟩⟩
    · intro h
      rcases h with ⟨hTs, hTS'⟩ | ⟨T', hT', rfl⟩
      · exact ⟨hTs, fun x hx => (mem_sDiff.mp (hTS' x hx)).1⟩
      · have ⟨hT's, hT'sub⟩ := (mem_powerset_iff hS's).mp hT'
        refine ⟨isStrict_sInsert hT's, fun x hx => ?_⟩
        rcases mem_sInsert.mp hx with rfl | hx'
        · exact hb
        · exact (mem_sDiff.mp (hT'sub x hx')).1
  unfold delta0
  rw [listSum_perm_of_nodup (nodup_powerset hS) hnd2 hiff]
  dsimp only [P2]
  rw [listSum_append, listSum_map, ← listSum_add]
  apply listSum_eq_zero; intro T hT
  have ⟨hTs, hTsub⟩ := (mem_powerset_iff hS's).mp hT
  have hbT : b ∉ T := fun hm => hb_not_S' (hTsub b hm)
  have hTS : ∀ x ∈ T, x ∈ S := fun x hx => (mem_sDiff.mp (hTsub x hx)).1
  have hTlen : T.length ≤ S'.length := length_le_of_subset hTs hS's hTsub
  have hins_len : (sInsert b T).length = T.length + 1 := by rw [sInsert_length hTs, ite_eq_right hbT]
  have hedge_eq : hasEdge H.isEdge (sInsert b T) = hasEdge H.isEdge T := by
    cases h1 : hasEdge H.isEdge (sInsert b T) <;> cases h2 : hasEdge H.isEdge T <;> try rfl
    · have htr := hasEdge_mono hTs (isStrict_sInsert (x := b) hTs) (fun x hx => mem_sInsert.mpr (Or.inr hx)) h2
      rw [htr] at h1; cases h1
    · rcases (hasEdge_eq_true_iff (isStrict_sInsert hTs)).mp h1 with ⟨E, hEs, hEsub, hEe⟩
      have hES : ∀ x ∈ E, x ∈ S := fun x hx => by
        rcases mem_sInsert.mp (hEsub x hx) with rfl | hxT
        · exact hb
        · exact hTS x hxT
      have hbE : b ∉ E := hiso E hEs hES hEe
      have hET : ∀ x ∈ E, x ∈ T := fun x hx =>
        (mem_sInsert.mp (hEsub x hx)).resolve_left (fun he => hbE (he ▸ hx))
      have htr := (hasEdge_eq_true_iff hTs).mpr ⟨E, hEs, hET, hEe⟩
      rw [htr] at h2; cases h2
  have hmu_eq : H.mu0 m (sInsert b T) = H.mu0 m T := by
    unfold mu0; rw [hedge_eq]
    cases he : hasEdge H.isEdge T
    · simp only [Bool.false_eq_true, ite_false]
      have hlt_ins : (sInsert b T).length < 2 * r := by
        cases hcond with
        | inl hlt => omega
        | inr hSe =>
          by_cases hfull : (sInsert b T).length = S.length
          · have heqS : sInsert b T = S := eq_of_subset_length (isStrict_sInsert hTs) hS
              (fun x hx => match mem_sInsert.mp hx with | Or.inl rfl => hb | Or.inr hm => hTS x hm) hfull
            rw [heqS] at hedge_eq; rw [hSe] at hedge_eq; rw [he] at hedge_eq; cases hedge_eq
          · omega
      have hlt_T : T.length < 2 * r := by omega
      rw [ite_eq_left hlt_ins, ite_eq_left hlt_T]
    · simp only [ite_true]
  have hsub_len : S.length - T.length = (S.length - (sInsert b T).length) + 1 := by omega
  rw [hmu_eq, hsub_len, negOnePow_succ, Int.neg_mul]; omega

/-- Alternating constant sum over `powerset S` vanishes for every nonempty strict list `S`. -/
theorem altSum_powerset_const {S : List Nat} (hS : IsStrict S) (hne : S ≠ []) (c : Int) :
    listSum (powerset S) (fun T => negOnePow (S.length - T.length) * c) = 0 := by
  cases S with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    have ht := isStrict_tail hS
    simp only [powerset, listSum_append, listSum_map, List.length_cons]
    rw [← listSum_add]
    apply listSum_eq_zero; intro T hT
    have ⟨hTs, hTsub⟩ := (mem_powerset_iff ht).mp hT
    have hle : T.length ≤ t.length := length_le_of_subset hTs ht hTsub
    have h1 : t.length + 1 - T.length = (t.length - T.length) + 1 := by omega
    have h2 : t.length + 1 - (T.length + 1) = t.length - T.length := by omega
    rw [h1, h2, negOnePow_succ, Int.neg_mul]; omega

theorem hasEdge_false_of_length_le_r {S : List Nat} (hS : IsStrict S) (hlen : S.length ≤ r) :
    hasEdge H.isEdge S = false := by
  cases he : hasEdge H.isEdge S
  · rfl
  · rcases (hasEdge_eq_true_iff hS).mp he with ⟨E, hEs, hES, hEe⟩
    have hEl := (H.edge_valid E hEe).2
    have hle := length_le_of_subset hEs hS hES
    omega

theorem delta0_empty (m : Int) : H.delta0 m [] = m - 1 := by
  have hno : hasEdge H.isEdge [] = false := H.hasEdge_false_of_length_le_r isStrict_nil (Nat.zero_le _)
  have hpos : (0 : Nat) < 2 * r := by have := H.hr; omega
  unfold delta0 mu0
  simp [powerset, listSum, negOnePow, hno, hpos]

theorem delta0_efree_lt (m : Int) {S : List Nat} (hS : IsStrict S) (hne : S ≠ [])
    (hlen : S.length < 2 * r) (hef : hasEdge H.isEdge S = false) :
    H.delta0 m S = 0 := by
  cases S with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    apply H.delta0_eq_zero_of_isolated m hS (by omega) (Or.inl hlen) (List.mem_cons_self ..)
    intro E hEs hES hEe
    have htr := (hasEdge_eq_true_iff hS).mpr ⟨E, hEs, hES, hEe⟩
    rw [htr] at hef; cases hef

theorem delta0_of_len_1_to_r (m : Int) {S : List Nat} (hS : IsStrict S)
    (h1 : 1 ≤ S.length) (h2 : S.length ≤ r) : H.delta0 m S = 0 := by
  have hne : S ≠ [] := by intro h; subst h; simp at h1
  have hlt : S.length < 2 * r := by have := H.hr; omega
  exact H.delta0_efree_lt m hS hne hlt (H.hasEdge_false_of_length_le_r hS h2)

theorem delta0_efree_2r (m : Int) {S : List Nat} (hS : IsStrict S)
    (hlen : S.length = 2 * r) (hef : hasEdge H.isEdge S = false) :
    H.delta0 m S = H.sharedComp S := by
  have hne : S ≠ [] := by intro h; subst h; have := H.hr; simp at hlen; omega
  have hSmem : S ∈ powerset S := (mem_powerset_iff hS).mpr ⟨hS, fun _ hx => hx⟩
  have hsplit : ∀ T ∈ powerset S,
      negOnePow (S.length - T.length) * H.mu0 m T =
      negOnePow (S.length - T.length) * (m - 1) +
      (if T = S then H.sharedComp S else 0) := by
    intro T hT
    have ⟨hTs, hTS⟩ := (mem_powerset_iff hS).mp hT
    have hTef : hasEdge H.isEdge T = false := by
      cases ht : hasEdge H.isEdge T
      · rfl
      · have htr := hasEdge_mono hTs hS hTS ht; rw [htr] at hef; cases hef
    have hTle : T.length ≤ S.length := length_le_of_subset hTs hS hTS
    by_cases hTeq : T = S
    · subst hTeq
      have hsub0 : T.length - T.length = 0 := Nat.sub_self _
      have hnotlt : ¬ (T.length < 2 * r) := by omega
      unfold mu0; simp [hTef, hnotlt, hsub0, negOnePow]
    · have hTlt : T.length < 2 * r := by
        by_cases he : T.length = S.length
        · exact False.elim (hTeq (eq_of_subset_length hTs hS hTS he))
        · omega
      unfold mu0; simp [hTef, hTlt, hTeq]
  unfold delta0
  rw [listSum_congr hsplit, listSum_add, altSum_powerset_const hS hne (m - 1),
      listSum_single (nodup_powerset hS) hSmem (fun _ => H.sharedComp S)]; omega

theorem delta0_single_edge (m : Int) {E : List Nat} (hEe : H.isEdge E = true) :
    H.delta0 m E = -(m - 1) := by
  have ⟨hEv, hEl⟩ := H.edge_valid E hEe
  have hEs := hEv.1
  have hne : E ≠ [] := by intro h; subst h; simp at hEl
  have hEmem : E ∈ powerset E := (mem_powerset_iff hEs).mpr ⟨hEs, fun _ hx => hx⟩
  have hEedge : hasEdge H.isEdge E = true := (hasEdge_eq_true_iff hEs).mpr ⟨E, hEs, fun _ hx => hx, hEe⟩
  have hsplit : ∀ T ∈ powerset E,
      negOnePow (E.length - T.length) * H.mu0 m T =
      negOnePow (E.length - T.length) * (m - 1) +
      (if T = E then -(m - 1) else 0) := by
    intro T hT
    have ⟨hTs, hTE⟩ := (mem_powerset_iff hEs).mp hT
    have hTle : T.length ≤ E.length := length_le_of_subset hTs hEs hTE
    by_cases hTeq : T = E
    · subst hTeq
      have hsub0 : T.length - T.length = 0 := Nat.sub_self _
      unfold mu0; simp [hEedge, hsub0, negOnePow]; omega
    · have hTler : T.length ≤ r := by
        by_cases he : T.length = E.length
        · exact False.elim (hTeq (eq_of_subset_length hTs hEs hTE he))
        · omega
      have hTef : hasEdge H.isEdge T = false := H.hasEdge_false_of_length_le_r hTs hTler
      have hTlt : T.length < 2 * r := by have := H.hr; omega
      unfold mu0; simp [hTef, hTlt, hTeq]
  unfold delta0
  rw [listSum_congr hsplit, listSum_add, altSum_powerset_const hEs hne (m - 1),
      listSum_single (nodup_powerset hEs) hEmem (fun _ => -(m - 1))]; omega

theorem M0_diag_eq (m : Int) {A : List Nat} (hA : IsStrict A) (hlen : A.length ≤ r) :
    H.M0 m A A = (m - 1) ^ (A.length + 1) := by
  have hsi : sInter A A = A := isStrict_ext (isStrict_sInter hA) hA (fun x => by rw [mem_sInter]; simp)
  have hsd : sSymDiff A A = [] := isStrict_ext (isStrict_sSymDiff hA) isStrict_nil (fun x => by rw [mem_sSymDiff]; simp)
  have hnil : [] ∈ powerset A := (mem_powerset_iff hA).mpr ⟨isStrict_nil, fun _ hm => nomatch hm⟩
  unfold M0; rw [hsi, hsd]
  have hsingle : ∀ K ∈ powerset A,
      (m - 1) ^ (A.length - K.length) * (m - 2) ^ K.length * H.delta0 m (sUnion [] K) =
      if K = [] then (m - 1) ^ (A.length + 1) else 0 := by
    intro K hK
    have ⟨hKs, hKA⟩ := (mem_powerset_iff hA).mp hK
    rw [sUnion_nil_left]
    by_cases hKn : K = []
    · subst hKn; rw [ite_eq_left rfl, H.delta0_empty]; simp [Int.pow_succ]
    · rw [ite_eq_right hKn]
      have hK1 : 1 ≤ K.length := by cases K with | nil => exact False.elim (hKn rfl) | cons _ _ => simp
      have hKr : K.length ≤ r := Nat.le_trans (length_le_of_subset hKs hA hKA) hlen
      rw [H.delta0_of_len_1_to_r m hKs hK1 hKr, Int.mul_zero]
  rw [listSum_congr hsingle, listSum_single (nodup_powerset hA) hnil (fun _ => (m - 1) ^ (A.length + 1))]

theorem R0_empty_empty (m : Int) : H.R0 m [] [] = m - 1 := by
  have hm0 : H.M0 m [] [] = m - 1 := by
    have := H.M0_diag_eq m isStrict_nil (Nat.zero_le _); simpa [Int.pow_one] using this
  have hq0 : H.Q1Mat m [] [] = 0 := by
    unfold Q1Mat; apply listSum_eq_zero; intro z _
    have hc : H.coeffQ1 m z [] = 0 := by
      have hr := H.hr; unfold coeffQ1
      rw [ite_eq_right (by simp), ite_eq_right (fun h => by have := h.1; simp at this; omega)]
    rw [hc]; simp
  unfold R0; rw [hm0, hq0]; omega

theorem R0_empty_ne (m : Int) {B : List Nat} (hB : IsStrict B) (hne : B ≠ []) (hlen : B.length ≤ r) :
    H.R0 m [] B = 0 := by
  have hsi : sInter [] B = [] := rfl
  have hsd : sSymDiff [] B = B := isStrict_ext (isStrict_sSymDiff hB) hB (fun x => by rw [mem_sSymDiff]; simp)
  have hB1 : 1 ≤ B.length := by cases B with | nil => exact False.elim (hne rfl) | cons _ _ => simp
  have hm0 : H.M0 m [] B = 0 := by
    unfold M0; rw [hsi, hsd]; simp [powerset, listSum, sUnion_nil_right hB, H.delta0_of_len_1_to_r m hB hB1 hlen]
  have hq0 : H.Q1Mat m [] B = 0 := by
    unfold Q1Mat; apply listSum_eq_zero; intro z _
    have hc : H.coeffQ1 m z [] = 0 := by
      have hr := H.hr; unfold coeffQ1
      rw [ite_eq_right (by simp), ite_eq_right (fun h => by have := h.1; simp at this; omega)]
    rw [hc]; simp
  unfold R0; rw [hm0, hq0]; omega

theorem R0_ne_empty (m : Int) {A : List Nat} (hA : IsStrict A) (hne : A ≠ []) (hlen : A.length ≤ r) :
    H.R0 m A [] = 0 := by
  rw [H.R0_symm m hA isStrict_nil]; exact H.R0_empty_ne m hA hne hlen

theorem R0_singleton_all (m : Int) {z : Nat} (hz : z < N) {B : List Nat}
    (hB : ValidSub N B) (hlen : B.length ≤ r) : H.R0 m [z] B = 0 := by
  have hr := H.hr
  have hq_eq : H.Q1Mat m [z] B = (m - 1) * H.coeffQ1 m z B := by
    unfold Q1Mat
    have hsingle : ∀ y ∈ List.range N,
        H.coeffQ1 m y [z] * H.coeffQ1 m y B = if y = z then (m - 1) * H.coeffQ1 m y B else 0 := by
      intro y _
      by_cases hyz : y = z
      · subst hyz; rw [ite_eq_left rfl]; unfold coeffQ1; rw [ite_eq_left rfl]
      · rw [ite_eq_right hyz]
        have hc : H.coeffQ1 m y [z] = 0 := by
          unfold coeffQ1
          rw [ite_eq_right (fun h => hyz (List.cons.inj h).1.symm)]
          rw [ite_eq_right (fun h => by simp at h; omega)]
        rw [hc, Int.zero_mul]
    rw [listSum_congr hsingle, listSum_single List.nodup_range (List.mem_range.mpr hz) (fun y => (m - 1) * H.coeffQ1 m y B)]
  by_cases hBz : B = [z]
  · subst hBz
    have hm0 := H.M0_diag_eq m (isStrict_singleton z) (by simp; omega)
    have hcz : H.coeffQ1 m z [z] = m - 1 := by unfold coeffQ1; rw [ite_eq_left rfl]
    unfold R0; rw [hm0, hq_eq, hcz]; simp [Int.pow_succ]
  · by_cases hBnil : B = []
    · subst hBnil; exact H.R0_ne_empty m (isStrict_singleton z) (by simp) (by simp; omega)
    · by_cases hzB : z ∈ B
      · have hcz : H.coeffQ1 m z B = 0 := by
          unfold coeffQ1; rw [ite_eq_right hBz]
          have hcon : B.contains z = true := List.contains_iff_mem.mpr hzB
          rw [ite_eq_right (fun h => by rw [hcon] at h; simp at h)]
        have hsi : sInter [z] B = [z] := by
          unfold sInter; simp [hzB]
        have hD : sSymDiff [z] B = sDiff B [z] := isStrict_ext (isStrict_sSymDiff hB.1) (isStrict_sDiff hB.1) (fun x => by
          rw [mem_sSymDiff, mem_sDiff, List.mem_singleton]
          exact ⟨fun h => h.elim (fun ⟨rfl, hnb⟩ => False.elim (hnb hzB)) id, Or.inr⟩)
        have hDs : IsStrict (sDiff B [z]) := isStrict_sDiff hB.1
        have hDne : sDiff B [z] ≠ [] := by
          intro hnil
          apply hBz; apply isStrict_ext hB.1 (isStrict_singleton z); intro x; rw [List.mem_singleton]
          refine ⟨fun hx => ?_, fun he => he ▸ hzB⟩
          by_cases hxz : x = z
          · exact hxz
          · have : x ∈ sDiff B [z] := mem_sDiff.mpr ⟨hx, fun hm => hxz (List.mem_singleton.mp hm)⟩
            rw [hnil] at this; cases this
        have hD1 : 1 ≤ (sDiff B [z]).length := by cases h : sDiff B [z] with | nil => exact False.elim (hDne h) | cons _ _ => simp
        have hDr : (sDiff B [z]).length ≤ r := Nat.le_trans (length_le_of_subset hDs hB.1 (fun x hx => (mem_sDiff.mp hx).1)) hlen
        have hDu : sUnion (sDiff B [z]) [z] = B := isStrict_ext (isStrict_sUnion (isStrict_singleton z)) hB.1 (fun x => by
          simp only [mem_sUnion, mem_sDiff, List.mem_singleton]
          exact ⟨fun h => h.elim (fun h1 => h1.1) (fun he => he ▸ hzB),
                 fun hx => if he : x = z then Or.inr he else Or.inl ⟨hx, he⟩⟩)
        have hB1 : 1 ≤ B.length := by cases B with | nil => exact False.elim (hBnil rfl) | cons _ _ => simp
        have hm0 : H.M0 m [z] B = 0 := by
          unfold M0; rw [hsi, hD]
          simp only [powerset, listSum_append, listSum_map, listSum_cons, listSum_nil, Int.add_zero]
          rw [sUnion_nil_right hDs, hDu, H.delta0_of_len_1_to_r m hDs hD1 hDr,
              H.delta0_of_len_1_to_r m hB.1 hB1 hlen]; simp
        unfold R0; rw [hm0, hq_eq, hcz]; simp
      · have hcon : B.contains z = false := contains_eq_false_of_not_mem hzB
        have hsi : sInter [z] B = [] := by
          unfold sInter; simp [hzB]
        have hD : sSymDiff [z] B = sInsert z B := isStrict_ext (isStrict_sSymDiff hB.1) (isStrict_sInsert hB.1) (fun x => by
          rw [mem_sSymDiff, mem_sInsert, List.mem_singleton]
          exact ⟨fun h => h.elim (fun ⟨he, _⟩ => Or.inl he) (fun ⟨hb, _⟩ => Or.inr hb),
                 fun h => h.elim (fun he => Or.inl ⟨he, he ▸ hzB⟩) (fun hb => Or.inr ⟨hb, fun he => hzB (he ▸ hb)⟩)⟩)
        have hDs : IsStrict (sInsert z B) := isStrict_sInsert hB.1
        have hDlen : (sInsert z B).length = B.length + 1 := by rw [sInsert_length hB.1, ite_eq_right hzB]
        have hm0 : H.M0 m [z] B = H.delta0 m (sInsert z B) := by
          unfold M0; rw [hsi, hD]; simp [powerset, listSum, sUnion_nil_right hDs]
        by_cases hBr : B.length = r
        · by_cases hEe : H.isEdge (sInsert z B) = true
          · have hd : H.delta0 m (sInsert z B) = -(m - 1) := H.delta0_single_edge m hEe
            have hcz : H.coeffQ1 m z B = -1 := by
              unfold coeffQ1; rw [ite_eq_right hBz, ite_eq_left ⟨hBr, by rw [hcon]; rfl, hEe⟩]
            unfold R0; rw [hm0, hd, hq_eq, hcz]; omega
          · have hEef : H.isEdge (sInsert z B) = false := by cases h : H.isEdge (sInsert z B) with | false => rfl | true => exact False.elim (hEe h)
            have hef : hasEdge H.isEdge (sInsert z B) = false := by
              cases he : hasEdge H.isEdge (sInsert z B)
              · rfl
              · rcases (hasEdge_eq_true_iff hDs).mp he with ⟨E, hEs, hED, hEe'⟩
                have hEl := (H.edge_valid E hEe').2
                have hEq : E = sInsert z B := eq_of_subset_length hEs hDs hED (by omega)
                rw [hEq] at hEe'; rw [hEef] at hEe'; cases hEe'
            have hd : H.delta0 m (sInsert z B) = 0 :=
              H.delta0_efree_lt m hDs (by intro h; rw [h] at hDlen; simp at hDlen) (by omega) hef
            have hcz : H.coeffQ1 m z B = 0 := by
              unfold coeffQ1; rw [ite_eq_right hBz, ite_eq_right (fun h => by rw [hEef] at h; simp at h)]
            unfold R0; rw [hm0, hd, hq_eq, hcz]; simp
        · have hd : H.delta0 m (sInsert z B) = 0 :=
            H.delta0_of_len_1_to_r m hDs (by omega) (by omega)
          have hcz : H.coeffQ1 m z B = 0 := by
            unfold coeffQ1; rw [ite_eq_right hBz, ite_eq_right (fun h => hBr h.1)]
          unfold R0; rw [hm0, hd, hq_eq, hcz]; simp

theorem R0_all_singleton (m : Int) {A : List Nat} (hA : ValidSub N A) (hlen : A.length ≤ r)
    {z : Nat} (hz : z < N) : H.R0 m A [z] = 0 := by
  rw [H.R0_symm m hA.1 (isStrict_singleton z)]; exact H.R0_singleton_all m hz hA hlen

/-! ### Pair-Edge Counts, `Q1Mat` Bound, `sharedComp` Bound, & `delta0` Bound -/

/-- All `(r + 1)`-hyperedges containing both `u` and `v`. -/
def pairEdges (u v : Nat) : List (List Nat) :=
  (subsetsOfSize N (r + 1)).filter (fun E => H.isEdge E && E.contains u && E.contains v)

theorem length_pairEdges_le {u v : Nat} (hne : u ≠ v) (hu : u < N) (hv : v < N) :
    (H.pairEdges u v).length ≤ Δ2 := by
  by_cases huv : u < v
  · exact H.pair_codeg u v huv hv
  · have hvu : v < u := by omega
    have heq : H.pairEdges u v = H.pairEdges v u := by
      unfold pairEdges
      apply List.filter_congr; intro E _
      cases H.isEdge E <;> cases E.contains u <;> cases E.contains v <;> rfl
    rw [heq]; exact H.pair_codeg v u hvu hu

/-- For ANY valid `r`-subset `J`, at most `Δ2` vertices `z < N` satisfy `z ∉ J ∧ sInsert z J ∈ E`. -/
theorem pair_ext_count_le {J : List Nat} (hJ : ValidSub N J) (hlen : J.length = r) :
    ((List.range N).filter (fun z => !J.contains z && H.isEdge (sInsert z J))).length ≤ Δ2 := by
  have hr := H.hr
  cases hJc : J with
  | nil => rw [hJc] at hlen; simp at hlen; omega
  | cons a rest =>
    cases hrc : rest with
    | nil => rw [hJc, hrc] at hlen; simp at hlen; omega
    | cons b tail =>
      have hab : a < b := by rw [hJc, hrc] at hJ; exact hJ.1.1
      have haN : a < N := hJ.2 a (by rw [hJc]; exact List.mem_cons_self ..)
      have hbN : b < N := hJ.2 b (by rw [hJc, hrc]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))
      let Z := (List.range N).filter (fun z => !J.contains z && H.isEdge (sInsert z J))
      have hinj : ∀ z1 ∈ Z, ∀ z2 ∈ Z, sInsert z1 J = sInsert z2 J → z1 = z2 := by
        intro z1 hz1 z2 hz2 heq
        have h1not : z1 ∉ J := by
          have hc := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hz1).2
          intro hm; rw [List.contains_iff_mem.mpr hm] at hc; simp at hc
        have hm1 : z1 ∈ sInsert z2 J := heq ▸ mem_sInsert.mpr (Or.inl rfl)
        exact (mem_sInsert.mp hm1).resolve_right h1not
      have hndM : (Z.map (fun z => sInsert z J)).Nodup :=
        nodup_map_of_inj_on (List.nodup_range.filter _) hinj
      have hsub : ∀ E ∈ Z.map (fun z => sInsert z J), E ∈ H.pairEdges a b := by
        intro E hE
        rcases List.mem_map.mp hE with ⟨z, hz, rfl⟩
        have hcond := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hz).2
        have hEe := hcond.2
        have ⟨hEv, hEl⟩ := H.edge_valid _ hEe
        rw [pairEdges, List.mem_filter]
        refine ⟨mem_subsetsOfSize_of_valid hEv hEl, ?_⟩
        have haE : a ∈ sInsert z J :=
          mem_sInsert.mpr (Or.inr (by rw [hJc]; exact List.mem_cons_self ..))
        have hbE : b ∈ sInsert z J :=
          mem_sInsert.mpr (Or.inr (by rw [hJc, hrc]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)))
        simp [hEe, haE, hbE]
      have hle := length_le_of_nodup_subset hndM hsub
      rw [List.length_map] at hle
      have hle' : Z.length ≤ Δ2 := Nat.le_trans hle (H.pair_codeg a b hab hbN)
      simpa [Z, hJc, hrc] using hle'

theorem Q1Mat_nonneg_of_ge2 (m : Int) {A B : List Nat} (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) :
    0 ≤ H.Q1Mat m A B := by
  unfold Q1Mat; apply listSum_nonneg; intro z _
  have h1 : H.coeffQ1 m z A = 0 ∨ H.coeffQ1 m z A = -1 := by
    unfold coeffQ1
    rw [ite_eq_right (fun h => by rw [h] at hA2; simp at hA2)]
    split <;> simp
  have h2 : H.coeffQ1 m z B = 0 ∨ H.coeffQ1 m z B = -1 := by
    unfold coeffQ1
    rw [ite_eq_right (fun h => by rw [h] at hB2; simp at hB2)]
    split <;> simp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

theorem Q1Mat_le_delta2 (m : Int) {A B : List Nat} (hA : ValidSub N A)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) :
    H.Q1Mat m A B ≤ (Δ2 : Int) := by
  by_cases hAr : A.length = r
  · have hle_sum : H.Q1Mat m A B ≤
        listSum (List.range N) (fun z => if !A.contains z && H.isEdge (sInsert z A) then 1 else 0) := by
      unfold Q1Mat; apply listSum_le; intro z _
      have h1 : H.coeffQ1 m z A = if !A.contains z && H.isEdge (sInsert z A) then -1 else 0 := by
        unfold coeffQ1
        rw [ite_eq_right (fun h => by rw [h] at hA2; simp at hA2)]
        by_cases hc : (!A.contains z) = true ∧ H.isEdge (sInsert z A) = true
        · rw [ite_eq_left ⟨hAr, hc.1, hc.2⟩, ite_eq_left ((Bool.and_eq_true _ _).mpr hc)]
        · rw [ite_eq_right (fun h => hc ⟨h.2.1, h.2.2⟩)]
          have hf : (!A.contains z && H.isEdge (sInsert z A)) = false := by
            cases h1 : !A.contains z <;> cases h2 : H.isEdge (sInsert z A) <;> try rfl
            exact False.elim (hc ⟨h1, h2⟩)
          rw [hf]; rfl
      have h2 : H.coeffQ1 m z B = 0 ∨ H.coeffQ1 m z B = -1 := by
        unfold coeffQ1
        rw [ite_eq_right (fun h => by rw [h] at hB2; simp at hB2)]
        split <;> simp
      rw [h1]
      cases (!A.contains z && H.isEdge (sInsert z A)) <;> rcases h2 with h2 | h2 <;> rw [h2] <;> decide
    rw [← listSum_filter_eq, listSum_const, Int.mul_one] at hle_sum
    have hcnt := Int.ofNat_le.mpr (H.pair_ext_count_le hA hAr)
    omega
  · have hz : H.Q1Mat m A B = 0 := by
      unfold Q1Mat; apply listSum_eq_zero; intro z _
      have hc : H.coeffQ1 m z A = 0 := by
        unfold coeffQ1
        rw [ite_eq_right (fun h => by rw [h] at hA2; simp at hA2), ite_eq_right (fun h => hAr h.1)]
      rw [hc, Int.zero_mul]
    rw [hz]; exact Int.natCast_nonneg Δ2

theorem sharedComp_le {S : List Nat} (hS : ValidSub N S) (hlen : S.length = 2 * r) :
    H.sharedComp S ≤ (2 ^ (2 * r - 1) : Int) * (Δ2 : Int) := by
  cases hSc : S with
  | nil => rw [hSc] at hlen; have := H.hr; simp at hlen; omega
  | cons s0 rest =>
    have hr := H.hr
    have hrest_len : rest.length = 2 * r - 1 := by rw [hSc] at hlen; simp at hlen; omega
    have hrest_val : ValidSub N rest := ⟨isStrict_tail (hSc ▸ hS.1), fun x hx => hS.2 x (hSc ▸ List.mem_cons_of_mem s0 hx)⟩
    have hs0N : s0 < N := hS.2 s0 (hSc ▸ List.mem_cons_self ..)
    unfold sharedComp
    have hinner : ∀ sub ∈ (powerset rest).filter (fun sub => decide (sub.length = r - 1)),
        listSum (List.range N) (fun z =>
          if !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))
          then 1 else 0) ≤ (Δ2 : Int) := by
      intro sub hsub
      have ⟨hsubP, hsubL⟩ := List.mem_filter.mp hsub
      have ⟨hsubS, hsubR⟩ := (mem_powerset_iff hrest_val.1).mp hsubP
      have hsubLen : sub.length = r - 1 := of_decide_eq_true hsubL
      have hJ1v : ValidSub N (s0 :: sub) :=
        ⟨isStrict_cons_iff.mpr ⟨fun x hx => isStrict_head_lt (hSc ▸ hS.1) x (hsubR x hx), hsubS⟩,
         fun x hx => match List.mem_cons.mp hx with | Or.inl rfl => hs0N | Or.inr hm => hrest_val.2 x (hsubR x hm)⟩
      have hJ1l : (s0 :: sub).length = r := by simp [hsubLen]; omega
      have hle1 : listSum (List.range N) (fun z =>
          if !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))
          then 1 else 0) ≤
        listSum (List.range N) (fun z =>
          if !(s0 :: sub).contains z && H.isEdge (sInsert z (s0 :: sub)) then 1 else 0) := by
        apply listSum_le; intro z _
        cases h1 : (s0 :: rest).contains z <;> cases h2 : (s0 :: sub).contains z <;>
        cases H.isEdge (sInsert z (s0 :: sub)) <;> cases H.isEdge (sInsert z (sDiff rest sub)) <;> try decide
        -- Impossible: `z ∈ s0 :: sub` yet `z ∉ s0 :: rest`!
        have hm := List.contains_iff_mem.mp h2
        have hmR : z ∈ s0 :: rest := match List.mem_cons.mp hm with
          | Or.inl rfl => List.mem_cons_self ..
          | Or.inr hs => List.mem_cons_of_mem s0 (hsubR z hs)
        rw [List.contains_iff_mem.mpr hmR] at h1; cases h1
      rw [← listSum_filter_eq, listSum_const, Int.mul_one] at hle1
      have hle2 : listSum (List.range N) (fun z =>
          if !(s0 :: sub).contains z && H.isEdge (sInsert z (s0 :: sub)) then 1 else 0) =
          (((List.range N).filter (fun z => !(s0 :: sub).contains z && H.isEdge (sInsert z (s0 :: sub)))).length : Int) := by
        rw [← listSum_filter_eq, listSum_const, Int.mul_one]
      have hcnt := Int.ofNat_le.mpr (H.pair_ext_count_le hJ1v hJ1l)
      have h1 : listSum (List.range N) (fun z =>
          if !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))
          then 1 else 0) =
          (((List.range N).filter (fun z => !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub)))).length : Int) := by
        rw [← listSum_filter_eq, listSum_const, Int.mul_one]
      omega
    have hsum1 : listSum ((powerset rest).filter (fun sub => decide (sub.length = r - 1))) (fun sub =>
        listSum (List.range N) (fun z =>
          if !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))
          then 1 else 0)) ≤
      listSum ((powerset rest).filter (fun sub => decide (sub.length = r - 1))) (fun _ => (Δ2 : Int)) :=
      listSum_le hinner
    rw [listSum_const] at hsum1
    have hflen : ((powerset rest).filter (fun sub => decide (sub.length = r - 1))).length ≤ 2 ^ (2 * r - 1) := by
      have h1 := List.length_filter_le (fun sub : List Nat => decide (sub.length = r - 1)) (powerset rest)
      rw [length_powerset, hrest_len] at h1; exact h1
    have hflenI : (((powerset rest).filter (fun sub => decide (sub.length = r - 1))).length : Int) ≤ (2 : Int) ^ (2 * r - 1) := by
      have := Int.ofNat_le.mpr hflen; simpa using this
    have hmul := Int.mul_le_mul_of_nonneg_right hflenI (Int.natCast_nonneg Δ2)
    change listSum ((powerset rest).filter (fun sub => decide (sub.length = r - 1))) (fun sub =>
        listSum (List.range N) (fun z =>
          if !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))
          then 1 else 0)) ≤ (2 : Int) ^ (2 * r - 1) * (Δ2 : Int)
    omega

theorem delta0_abs_le {m : Int} (hm : 1 ≤ m) (hΔm : (Δ2 : Int) ≤ m - 1)
    {S : List Nat} (hS : ValidSub N S) (hlen : S.length ≤ 2 * r) :
    (Int.natAbs (H.delta0 m S) : Int) ≤ (2 : Int) ^ (2 * r) * (m - 1) := by
  have hr := H.hr
  by_cases hfull : S.length = 2 * r ∧ hasEdge H.isEdge S = false
  · rw [H.delta0_efree_2r m hS.1 hfull.1 hfull.2]
    have hnn := H.sharedComp_nonneg S
    have habs := abs_int_def (H.sharedComp S)
    rw [ite_eq_left hnn] at habs; rw [habs]
    have hsc := H.sharedComp_le hS hfull.1
    have h2le : (2 : Int) ^ (2 * r - 1) ≤ (2 : Int) ^ (2 * r) := by
      have hnat : 2 ^ (2 * r - 1) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Int.ofNat_le.mpr hnat; simpa using this
    have h1 : (2 : Int) ^ (2 * r - 1) * (Δ2 : Int) ≤ (2 : Int) ^ (2 * r) * (m - 1) :=
      Int.mul_le_mul h2le hΔm (Int.natCast_nonneg Δ2) (Int.pow_nonneg (by decide))
    omega
  · -- Either `S.length < 2 * r`, or `S.length = 2 * r ∧ hasEdge S = true`: EVERY `T ∈ powerset S` has `|mu0 m T| ≤ m - 1`!
    unfold delta0
    have h1 := natAbs_listSum_le (powerset S) (fun T => negOnePow (S.length - T.length) * H.mu0 m T)
    have h2 : listSum (powerset S) (fun T => (Int.natAbs (negOnePow (S.length - T.length) * H.mu0 m T) : Int)) ≤
        listSum (powerset S) (fun _ => m - 1) := by
      apply listSum_le; intro T hT
      have ⟨hTs, hTS⟩ := (mem_powerset_iff hS.1).mp hT
      have hTle : T.length ≤ S.length := length_le_of_subset hTs hS.1 hTS
      rw [natAbs_mul_eq, natAbs_negOnePow, Int.one_mul]
      have hmu_b : 0 ≤ H.mu0 m T ∧ H.mu0 m T ≤ m - 1 := by
        unfold mu0
        cases he : hasEdge H.isEdge T
        · simp only [Bool.false_eq_true, ite_false]
          have hTlt : T.length < 2 * r := by
            by_cases hTeq : T.length = 2 * r
            · have hS2r : S.length = 2 * r := by omega
              have hEq : T = S := eq_of_subset_length hTs hS.1 hTS (by omega)
              rw [hEq] at he
              exact False.elim (hfull ⟨hS2r, he⟩)
            · omega
          rw [ite_eq_left hTlt]; omega
        · simp only [ite_true]; omega
      have habs := abs_int_def (H.mu0 m T)
      rw [ite_eq_left hmu_b.1] at habs; omega
    rw [listSum_const, length_powerset] at h2
    have hpow : ((2 ^ S.length : Nat) : Int) ≤ (2 : Int) ^ (2 * r) := by
      have hnat : 2 ^ S.length ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by decide) hlen
      have := Int.ofNat_le.mpr hnat; simpa using this
    have hmul := Int.mul_le_mul_of_nonneg_right hpow (by omega : 0 ≤ m - 1)
    omega

/-! ## Section 5. Constructive `N`-Independent Row Cover (`candRows H I`) & Exact Membership -/

/-- Exact 1-hop vertex pool around row `I`: `I` together with all vertices of edges meeting `I` in `≥ 2`. -/
def hop1Verts (I : List Nat) : List Nat :=
  I ++ I.flatMap (fun u => I.flatMap (fun v =>
    if u < v then (H.pairEdges u v).flatMap id else []))

/-- Exact 2-hop vertex pool around row `I`: `V1` together with all vertices of edges meeting `V1` in `≥ 2`. -/
def hop2Verts (I : List Nat) : List Nat :=
  let V1 := H.hop1Verts I
  V1 ++ V1.flatMap (fun u => V1.flatMap (fun v =>
    if u < v then (H.pairEdges u v).flatMap id else []))

/-- Constructive enumeration of all strictly-sorted subsets of `V` of size `≤ k`,
    with exact length `(V.length + 1) ^ k`. -/
def chooseSorted (V : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 =>
      let prev := chooseSorted V k
      prev ++ V.flatMap (fun x => prev.map (fun L => sInsert x L))

theorem length_chooseSorted (V : List Nat) : ∀ k : Nat, (chooseSorted V k).length = (V.length + 1) ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [chooseSorted, List.length_append]
    have hfm : ∀ (W : List Nat) (P : List (List Nat)),
        (W.flatMap (fun x => P.map (fun L => sInsert x L))).length = W.length * P.length := by
      intro W P
      induction W with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
        omega
    rw [hfm, length_chooseSorted V k, Nat.pow_succ]
    have hadd : (V.length + 1) ^ k + V.length * (V.length + 1) ^ k = (V.length + 1) ^ k * (V.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm V.length]; omega
    exact hadd

theorem mem_chooseSorted_of_subset {V : List Nat} :
    ∀ {k : Nat} {J : List Nat}, IsStrict J → J.length ≤ k → (∀ x ∈ J, x ∈ V) → J ∈ chooseSorted V k
  | 0, J, _, hlen, _ => by
    have hnil : J = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [chooseSorted]
  | k + 1, J, hJ, hlen, hJV => by
    simp only [chooseSorted, List.mem_append, List.mem_flatMap, List.mem_map]
    cases J with
    | nil => left; exact mem_chooseSorted_of_subset isStrict_nil (Nat.zero_le _) (fun _ hm => nomatch hm)
    | cons a t =>
      right
      refine ⟨a, hJV a (List.mem_cons_self ..), t,
        mem_chooseSorted_of_subset (isStrict_tail hJ) (by simp at hlen; omega)
          (fun x hx => hJV x (List.mem_cons_of_mem a hx)),
        sInsert_of_head_lt (isStrict_head_lt hJ)⟩

/-- Constructive twin-pair rows: all `r`-sets `J` that are twins of some pair `{u, v} ⊆ V1`. -/
def twinRows (V1 : List Nat) : List (List Nat) :=
  V1.flatMap (fun u => V1.flatMap (fun v =>
    if u < v then
      (subsetsOfSize N r).filter (fun J =>
        !J.contains u && !J.contains v && H.isEdge (sInsert u J) && H.isEdge (sInsert v J))
    else []))

/-- Constructive finite `N`-independent row candidate cover `candRows H I`. -/
def candRows (I : List Nat) : List (List Nat) :=
  chooseSorted (H.hop2Verts I) r ++ H.twinRows (H.hop1Verts I)

/-- Explicit `N`-independent length upper bounds for `hop1Verts`, `hop2Verts`, and `candRows`. -/
def v1Bound (r Δ2 : Nat) : Nat := r + r * (r * (Δ2 * (r + 1)))
def v2Bound (r Δ2 : Nat) : Nat := v1Bound r Δ2 + v1Bound r Δ2 * (v1Bound r Δ2 * (Δ2 * (r + 1)))
def candBound (r Δ2 Δpt : Nat) : Nat := (v2Bound r Δ2 + 1) ^ r + v1Bound r Δ2 * (v1Bound r Δ2 * Δpt)

theorem hop1Verts_lt {I : List Nat} (hI : ValidSub N I) : ∀ x ∈ H.hop1Verts I, x < N := by
  intro x hx
  unfold hop1Verts at hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hI.2 x h1
  · rcases List.mem_flatMap.mp h2 with ⟨u, _, hu⟩
    rcases List.mem_flatMap.mp hu with ⟨v, _, hv⟩
    split at hv
    · rcases List.mem_flatMap.mp hv with ⟨E, hE, hxE⟩
      exact (validSub_of_mem_subsetsOfSize (List.mem_filter.mp hE).1).1.2 x hxE
    · cases hv

theorem length_hop1Verts_le {I : List Nat} (hI : ValidSub N I) (hlen : I.length ≤ r) :
    (H.hop1Verts I).length ≤ v1Bound r Δ2 := by
  unfold hop1Verts v1Bound
  rw [List.length_append]
  have hfm : (I.flatMap (fun u => I.flatMap (fun v =>
      if u < v then (H.pairEdges u v).flatMap id else []))).length ≤ I.length * (I.length * (Δ2 * (r + 1))) := by
    apply length_flatMap_le; intro u hu
    apply length_flatMap_le; intro v hv
    by_cases huv : u < v
    · rw [ite_eq_left huv]
      have h1 : ((H.pairEdges u v).flatMap id).length ≤ (H.pairEdges u v).length * (r + 1) := by
        apply length_flatMap_le; intro E hE
        exact Nat.le_of_eq (validSub_of_mem_subsetsOfSize (List.mem_filter.mp hE).1).2
      have h2 := H.pair_codeg u v huv (hI.2 v hv)
      exact Nat.le_trans h1 (Nat.mul_le_mul_right (r + 1) h2)
    · rw [ite_eq_right huv]; exact Nat.zero_le _
  have hmono : I.length * (I.length * (Δ2 * (r + 1))) ≤ r * (r * (Δ2 * (r + 1))) :=
    Nat.mul_le_mul hlen (Nat.mul_le_mul_right _ hlen)
  omega

theorem length_hop2Verts_le {I : List Nat} (hI : ValidSub N I) (hlen : I.length ≤ r) :
    (H.hop2Verts I).length ≤ v2Bound r Δ2 := by
  unfold hop2Verts v2Bound
  let V1 := H.hop1Verts I
  have hV1lt : ∀ x ∈ V1, x < N := H.hop1Verts_lt hI
  have hV1len : V1.length ≤ v1Bound r Δ2 := H.length_hop1Verts_le hI hlen
  rw [List.length_append]
  have hfm : (V1.flatMap (fun u => V1.flatMap (fun v =>
      if u < v then (H.pairEdges u v).flatMap id else []))).length ≤ V1.length * (V1.length * (Δ2 * (r + 1))) := by
    apply length_flatMap_le; intro u _
    apply length_flatMap_le; intro v hv
    by_cases huv : u < v
    · rw [ite_eq_left huv]
      have h1 : ((H.pairEdges u v).flatMap id).length ≤ (H.pairEdges u v).length * (r + 1) := by
        apply length_flatMap_le; intro E hE
        exact Nat.le_of_eq (validSub_of_mem_subsetsOfSize (List.mem_filter.mp hE).1).2
      have h2 := H.pair_codeg u v huv (hV1lt v hv)
      exact Nat.le_trans h1 (Nat.mul_le_mul_right (r + 1) h2)
    · rw [ite_eq_right huv]; exact Nat.zero_le _
  have hmono : V1.length * (V1.length * (Δ2 * (r + 1))) ≤ v1Bound r Δ2 * (v1Bound r Δ2 * (Δ2 * (r + 1))) :=
    Nat.mul_le_mul hV1len (Nat.mul_le_mul_right _ hV1len)
  dsimp only [V1] at hV1len hfm hmono; omega

theorem length_candRows_le {I : List Nat} (hI : ValidSub N I) (hlen : I.length ≤ r) :
    (H.candRows I).length ≤ candBound r Δ2 Δpt := by
  unfold candRows candBound
  rw [List.length_append, length_chooseSorted]
  have hV1lt : ∀ x ∈ H.hop1Verts I, x < N := H.hop1Verts_lt hI
  have hV1len : (H.hop1Verts I).length ≤ v1Bound r Δ2 := H.length_hop1Verts_le hI hlen
  have hV2len : (H.hop2Verts I).length ≤ v2Bound r Δ2 := H.length_hop2Verts_le hI hlen
  have hch : ((H.hop2Verts I).length + 1) ^ r ≤ (v2Bound r Δ2 + 1) ^ r :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hV2len 1) r
  have htw : (H.twinRows (H.hop1Verts I)).length ≤ (H.hop1Verts I).length * ((H.hop1Verts I).length * Δpt) := by
    unfold twinRows
    apply length_flatMap_le; intro u _
    apply length_flatMap_le; intro v hv
    by_cases huv : u < v
    · rw [ite_eq_left huv]; exact H.pair_twin_codeg u v huv (hV1lt v hv)
    · rw [ite_eq_right huv]; exact Nat.zero_le _
  have htw2 : (H.twinRows (H.hop1Verts I)).length ≤ v1Bound r Δ2 * (v1Bound r Δ2 * Δpt) :=
    Nat.le_trans htw (Nat.mul_le_mul hV1len (Nat.mul_le_mul_right Δpt hV1len))
  omega

/-! ### Four Membership Helpers for `candRows H I` -/

theorem mem_hop1_of_pair_in_I {I E : List Nat} (hEe : H.isEdge E = true)
    {u v : Nat} (huI : u ∈ I) (hvI : v ∈ I) (hne : u ≠ v) (huE : u ∈ E) (hvE : v ∈ E) :
    ∀ z ∈ E, z ∈ H.hop1Verts I := by
  intro z hzE
  have ⟨hEv, hEl⟩ := H.edge_valid E hEe
  unfold hop1Verts
  apply List.mem_append_right
  have hpair : ∀ a b, a ∈ I → b ∈ I → a < b → a ∈ E → b ∈ E →
      z ∈ I.flatMap (fun u => I.flatMap (fun v => if u < v then (H.pairEdges u v).flatMap id else [])) := by
    intro a b haI hbI hab haE hbE
    refine List.mem_flatMap.mpr ⟨a, haI, List.mem_flatMap.mpr ⟨b, hbI, ?_⟩⟩
    rw [ite_eq_left hab]
    refine List.mem_flatMap.mpr ⟨E, ?_, hzE⟩
    rw [pairEdges, List.mem_filter]
    exact ⟨mem_subsetsOfSize_of_valid hEv hEl, by simp [hEe, haE, hbE]⟩
  by_cases huv : u < v
  · exact hpair u v huI hvI huv huE hvE
  · exact hpair v u hvI huI (by omega) hvE huE

theorem mem_hop2_of_pair_in_hop1 {I E : List Nat} (hEe : H.isEdge E = true)
    {u v : Nat} (hu1 : u ∈ H.hop1Verts I) (hv1 : v ∈ H.hop1Verts I) (hne : u ≠ v)
    (huE : u ∈ E) (hvE : v ∈ E) :
    ∀ z ∈ E, z ∈ H.hop2Verts I := by
  intro z hzE
  have ⟨hEv, hEl⟩ := H.edge_valid E hEe
  unfold hop2Verts
  apply List.mem_append_right
  have hpair : ∀ a b, a ∈ H.hop1Verts I → b ∈ H.hop1Verts I → a < b → a ∈ E → b ∈ E →
      z ∈ (H.hop1Verts I).flatMap (fun u => (H.hop1Verts I).flatMap (fun v =>
        if u < v then (H.pairEdges u v).flatMap id else [])) := by
    intro a b ha1 hb1 hab haE hbE
    refine List.mem_flatMap.mpr ⟨a, ha1, List.mem_flatMap.mpr ⟨b, hb1, ?_⟩⟩
    rw [ite_eq_left hab]
    refine List.mem_flatMap.mpr ⟨E, ?_, hzE⟩
    rw [pairEdges, List.mem_filter]
    exact ⟨mem_subsetsOfSize_of_valid hEv hEl, by simp [hEe, haE, hbE]⟩
  by_cases huv : u < v
  · exact hpair u v hu1 hv1 huv huE hvE
  · exact hpair v u hv1 hu1 (by omega) hvE huE

theorem mem_twinRows_of_pair_in_hop1 {I J : List Nat} (hJ : ValidSub N J) (hJl : J.length = r)
    {u v : Nat} (hu1 : u ∈ H.hop1Verts I) (hv1 : v ∈ H.hop1Verts I) (hne : u ≠ v)
    (huJ : u ∉ J) (hvJ : v ∉ J)
    (hEu : H.isEdge (sInsert u J) = true) (hEv : H.isEdge (sInsert v J) = true) :
    J ∈ H.twinRows (H.hop1Verts I) := by
  have htw : ∀ a b, a ∈ H.hop1Verts I → b ∈ H.hop1Verts I → a < b →
      a ∉ J → b ∉ J →
      H.isEdge (sInsert a J) = true → H.isEdge (sInsert b J) = true →
      J ∈ H.twinRows (H.hop1Verts I) := by
    intro a b ha1 hb1 hab hna hnb hEa hEb
    unfold twinRows
    refine List.mem_flatMap.mpr ⟨a, ha1, List.mem_flatMap.mpr ⟨b, hb1, ?_⟩⟩
    rw [ite_eq_left hab, List.mem_filter]
    exact ⟨mem_subsetsOfSize_of_valid hJ hJl, by simp [hna, hnb, hEa, hEb]⟩
  by_cases huv : u < v
  · exact htw u v hu1 hv1 huv huJ hvJ hEu hEv
  · exact htw v u hv1 hu1 (by omega) hvJ huJ hEv hEu

theorem exists_two_distinct_of_len_ge_2 {L : List Nat} (hL : IsStrict L) (h2 : 2 ≤ L.length) :
    ∃ u v, u ∈ L ∧ v ∈ L ∧ u ≠ v := by
  cases L with
  | nil => simp at h2
  | cons a t =>
    cases t with
    | nil => simp at h2
    | cons b rest =>
      exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..),
        Nat.ne_of_lt hL.1⟩

/-- Exact cancellation lemma in Case 1: when `|I| = |J| = r`, `I ∩ J = ∅`, and `I ∪ J` is `E`-free,
    if `R_0(I, J) ≠ 0`, there is a NON-`{I, J}` unordered partition `{J1, J2}` of `I ∪ J` and `z ∉ I ∪ J`
    with `sInsert z J1 ∈ E` and `sInsert z J2 ∈ E`. -/
theorem exists_other_partition_of_R0_disj_efree (m : Int) {I J : List Nat}
    (hI : ValidSub N I) (hJ : ValidSub N J) (hIl : I.length = r) (hJl : J.length = r)
    (hdisj : sInter I J = []) (hef : hasEdge H.isEdge (sUnion I J) = false)
    (hne0 : H.R0 m I J ≠ 0) :
    ∃ J1 J2 z, IsStrict J1 ∧ IsStrict J2 ∧ J1.length = r ∧ J2.length = r ∧
      (∀ x, x ∈ sUnion I J ↔ x ∈ J1 ∨ x ∈ J2) ∧ sInter J1 J2 = [] ∧
      J1 ≠ I ∧ J1 ≠ J ∧ z < N ∧ z ∉ sUnion I J ∧
      H.isEdge (sInsert z J1) = true ∧ H.isEdge (sInsert z J2) = true := by
  have hr := H.hr
  let S := sUnion I J
  have hSs : IsStrict S := isStrict_sUnion hJ.1
  have hSlen : S.length = 2 * r := by
    have := length_sUnion_add_sInter hI.1 hJ.1; rw [hdisj] at this; simp at this
    dsimp only [S]; omega
  have hM0 : H.M0 m I J = H.sharedComp S := by
    have hSD : sSymDiff I J = S := isStrict_ext (isStrict_sSymDiff hJ.1) hSs (fun x => by
      rw [mem_sSymDiff, mem_sUnion]
      constructor
      · intro h; exact h.elim (fun a => Or.inl a.1) (fun b => Or.inr b.1)
      · intro h
        have hnot : ¬ (x ∈ I ∧ x ∈ J) := fun hb => by
          have : x ∈ sInter I J := mem_sInter.mpr hb; rw [hdisj] at this; cases this
        exact h.elim (fun hi => Or.inl ⟨hi, fun hj => hnot ⟨hi, hj⟩⟩)
                     (fun hj => Or.inr ⟨hj, fun hi => hnot ⟨hi, hj⟩⟩))
    unfold M0; rw [hdisj, hSD]
    simp only [powerset, listSum_cons, listSum_nil, Int.add_zero, List.length_nil, Nat.sub_zero, Int.pow_zero, Int.one_mul]
    rw [sUnion_nil_right hSs, H.delta0_efree_2r m hSs hSlen hef]
  cases hSc : S with
  | nil => rw [hSc] at hSlen; simp at hSlen; omega
  | cons s0 rest =>
    have hrest_s : IsStrict rest := isStrict_tail (hSc ▸ hSs)
    have hs0_not_rest : s0 ∉ rest := isStrict_head_not_mem (hSc ▸ hSs)
    have hs0_mem : s0 ∈ I ∨ s0 ∈ J := mem_sUnion.mp (by change s0 ∈ S; rw [hSc]; exact List.mem_cons_self ..)
    let sub0 : List Nat := if s0 ∈ I then sDiff I [s0] else sDiff J [s0]
    let subs := (powerset rest).filter (fun sub => decide (sub.length = r - 1))
    have hsub0_mem : sub0 ∈ subs := by
      rw [List.mem_filter, mem_powerset_iff hrest_s]
      by_cases hsI : s0 ∈ I
      · have hsJ : s0 ∉ J := fun hj => by
          have : s0 ∈ sInter I J := mem_sInter.mpr ⟨hsI, hj⟩; rw [hdisj] at this; cases this
        have hsub0_eq : sub0 = sDiff I [s0] := by dsimp only [sub0]; rw [ite_eq_left hsI]
        rw [hsub0_eq]
        refine ⟨⟨isStrict_sDiff hI.1, fun x hx => ?_⟩, decide_eq_true ?_⟩
        · have ⟨hxI, hne⟩ := mem_sDiff.mp hx
          have hxS : x ∈ s0 :: rest := hSc ▸ mem_sUnion.mpr (Or.inl hxI)
          exact (List.mem_cons.mp hxS).resolve_left (fun he => hne (List.mem_singleton.mpr he))
        · have hIeq : sInsert s0 (sDiff I [s0]) = I := isStrict_ext (isStrict_sInsert (isStrict_sDiff hI.1)) hI.1 (fun x => by
            rw [mem_sInsert, mem_sDiff, List.mem_singleton]
            exact ⟨fun h => h.elim (fun he => he ▸ hsI) (fun h1 => h1.1),
                   fun hx => if he : x = s0 then Or.inl he else Or.inr ⟨hx, he⟩⟩)
          have hlen1 := congrArg List.length hIeq
          rw [sInsert_length (isStrict_sDiff hI.1), ite_eq_right (fun hm => (mem_sDiff.mp hm).2 (List.mem_cons_self ..))] at hlen1
          omega
      · have hsJ : s0 ∈ J := hs0_mem.resolve_left hsI
        have hsub0_eq : sub0 = sDiff J [s0] := by dsimp only [sub0]; rw [ite_eq_right hsI]
        rw [hsub0_eq]
        refine ⟨⟨isStrict_sDiff hJ.1, fun x hx => ?_⟩, decide_eq_true ?_⟩
        · have ⟨hxJ, hne⟩ := mem_sDiff.mp hx
          have hxS : x ∈ s0 :: rest := hSc ▸ mem_sUnion.mpr (Or.inr hxJ)
          exact (List.mem_cons.mp hxS).resolve_left (fun he => hne (List.mem_singleton.mpr he))
        · have hJeq : sInsert s0 (sDiff J [s0]) = J := isStrict_ext (isStrict_sInsert (isStrict_sDiff hJ.1)) hJ.1 (fun x => by
            rw [mem_sInsert, mem_sDiff, List.mem_singleton]
            exact ⟨fun h => h.elim (fun he => he ▸ hsJ) (fun h1 => h1.1),
                   fun hx => if he : x = s0 then Or.inl he else Or.inr ⟨hx, he⟩⟩)
          have hlen1 := congrArg List.length hJeq
          rw [sInsert_length (isStrict_sDiff hJ.1), ite_eq_right (fun hm => (mem_sDiff.mp hm).2 (List.mem_cons_self ..))] at hlen1
          omega
    -- Check that the `sub0` term in `sharedComp (s0 :: rest)` EQUALS `Q1Mat m I J`!
    let termZ (sub : List Nat) : Int :=
      listSum (List.range N) (fun z =>
        if !(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))
        then 1 else 0)
    have hterm0 : termZ sub0 = H.Q1Mat m I J := by
      have hpair0 : (s0 :: sub0 = I ∧ sDiff rest sub0 = J) ∨ (s0 :: sub0 = J ∧ sDiff rest sub0 = I) := by
        by_cases hsI : s0 ∈ I
        · left
          have hsJ : s0 ∉ J := fun hj => by
            have : s0 ∈ sInter I J := mem_sInter.mpr ⟨hsI, hj⟩; rw [hdisj] at this; cases this
          dsimp only [sub0]; rw [ite_eq_left hsI]
          have h1 : s0 :: sDiff I [s0] = I := by
            have hlt : ∀ x ∈ sDiff I [s0], s0 < x := fun x hx => by
              have ⟨hxI, hne⟩ := mem_sDiff.mp hx
              have hxR : x ∈ rest := (List.mem_cons.mp (hSc ▸ mem_sUnion.mpr (Or.inl hxI))).resolve_left (fun he => hne (List.mem_singleton.mpr he))
              exact isStrict_head_lt (hSc ▸ hSs) x hxR
            apply isStrict_ext (isStrict_cons_iff.mpr ⟨hlt, isStrict_sDiff hI.1⟩) hI.1; intro x
            rw [List.mem_cons, mem_sDiff, List.mem_singleton]
            exact ⟨fun h => h.elim (fun he => he ▸ hsI) (fun h1 => h1.1),
                   fun hx => if he : x = s0 then Or.inl he else Or.inr ⟨hx, he⟩⟩
          have h2 : sDiff rest (sDiff I [s0]) = J := by
            apply isStrict_ext (isStrict_sDiff hrest_s) hJ.1; intro x
            rw [mem_sDiff, mem_sDiff, List.mem_singleton]
            constructor
            · intro ⟨hxR, hnot⟩
              have hxS : x ∈ S := hSc ▸ List.mem_cons_of_mem s0 hxR
              have hne : x ≠ s0 := fun he => hs0_not_rest (he ▸ hxR)
              exact (mem_sUnion.mp hxS).resolve_left (fun hxI => hnot ⟨hxI, hne⟩)
            · intro hxJ
              have hne : x ≠ s0 := fun he => hsJ (he ▸ hxJ)
              have hxR : x ∈ rest := (List.mem_cons.mp (hSc ▸ mem_sUnion.mpr (Or.inr hxJ))).resolve_left hne
              refine ⟨hxR, fun ⟨hxI, _⟩ => ?_⟩
              have : x ∈ sInter I J := mem_sInter.mpr ⟨hxI, hxJ⟩; rw [hdisj] at this; cases this
          exact ⟨h1, h2⟩
        · right
          have hsJ : s0 ∈ J := hs0_mem.resolve_left hsI
          dsimp only [sub0]; rw [ite_eq_right hsI]
          have h1 : s0 :: sDiff J [s0] = J := by
            have hlt : ∀ x ∈ sDiff J [s0], s0 < x := fun x hx => by
              have ⟨hxJ, hne⟩ := mem_sDiff.mp hx
              have hxR : x ∈ rest := (List.mem_cons.mp (hSc ▸ mem_sUnion.mpr (Or.inr hxJ))).resolve_left (fun he => hne (List.mem_singleton.mpr he))
              exact isStrict_head_lt (hSc ▸ hSs) x hxR
            apply isStrict_ext (isStrict_cons_iff.mpr ⟨hlt, isStrict_sDiff hJ.1⟩) hJ.1; intro x
            rw [List.mem_cons, mem_sDiff, List.mem_singleton]
            exact ⟨fun h => h.elim (fun he => he ▸ hsJ) (fun h1 => h1.1),
                   fun hx => if he : x = s0 then Or.inl he else Or.inr ⟨hx, he⟩⟩
          have h2 : sDiff rest (sDiff J [s0]) = I := by
            apply isStrict_ext (isStrict_sDiff hrest_s) hI.1; intro x
            rw [mem_sDiff, mem_sDiff, List.mem_singleton]
            constructor
            · intro ⟨hxR, hnot⟩
              have hxS : x ∈ S := hSc ▸ List.mem_cons_of_mem s0 hxR
              have hne : x ≠ s0 := fun he => hs0_not_rest (he ▸ hxR)
              exact (mem_sUnion.mp hxS).resolve_right (fun hxJ => hnot ⟨hxJ, hne⟩)
            · intro hxI
              have hne : x ≠ s0 := fun he => hsI (he ▸ hxI)
              have hxR : x ∈ rest := (List.mem_cons.mp (hSc ▸ mem_sUnion.mpr (Or.inl hxI))).resolve_left hne
              refine ⟨hxR, fun ⟨hxJ, _⟩ => ?_⟩
              have : x ∈ sInter I J := mem_sInter.mpr ⟨hxI, hxJ⟩; rw [hdisj] at this; cases this
          exact ⟨h1, h2⟩
      unfold Q1Mat; dsimp only [termZ]
      apply listSum_congr; intro z _
      have hcI : H.coeffQ1 m z I = if !I.contains z && H.isEdge (sInsert z I) then -1 else 0 := by
        unfold coeffQ1; rw [ite_eq_right (fun h => by rw [h] at hIl; simp at hIl; omega)]
        by_cases h : (!I.contains z) = true ∧ H.isEdge (sInsert z I) = true
        · rw [ite_eq_left ⟨hIl, h.1, h.2⟩, ite_eq_left ((Bool.and_eq_true _ _).mpr h)]
        · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.2.2⟩)]
          have hf : (!I.contains z && H.isEdge (sInsert z I)) = false := by
            cases h1 : !I.contains z <;> cases h2 : H.isEdge (sInsert z I) <;> try rfl
            exact False.elim (h ⟨h1, h2⟩)
          rw [hf]; rfl
      have hcJ : H.coeffQ1 m z J = if !J.contains z && H.isEdge (sInsert z J) then -1 else 0 := by
        unfold coeffQ1; rw [ite_eq_right (fun h => by rw [h] at hJl; simp at hJl; omega)]
        by_cases h : (!J.contains z) = true ∧ H.isEdge (sInsert z J) = true
        · rw [ite_eq_left ⟨hJl, h.1, h.2⟩, ite_eq_left ((Bool.and_eq_true _ _).mpr h)]
        · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.2.2⟩)]
          have hf : (!J.contains z && H.isEdge (sInsert z J)) = false := by
            cases h1 : !J.contains z <;> cases h2 : H.isEdge (sInsert z J) <;> try rfl
            exact False.elim (h ⟨h1, h2⟩)
          rw [hf]; rfl
      have hnotS : (!(s0 :: rest).contains z) = (!I.contains z && !J.contains z) := by
        cases h1 : (s0 :: rest).contains z <;> cases h2 : I.contains z <;> cases h3 : J.contains z <;> try rfl
        · have : z ∈ s0 :: rest := hSc ▸ mem_sUnion.mpr (Or.inr (List.contains_iff_mem.mp h3))
          rw [List.contains_iff_mem.mpr this] at h1; cases h1
        · have : z ∈ s0 :: rest := hSc ▸ mem_sUnion.mpr (Or.inl (List.contains_iff_mem.mp h2))
          rw [List.contains_iff_mem.mpr this] at h1; cases h1
        · have : z ∈ s0 :: rest := hSc ▸ mem_sUnion.mpr (Or.inl (List.contains_iff_mem.mp h2))
          rw [List.contains_iff_mem.mpr this] at h1; cases h1
        · have hm := mem_sUnion.mp (hSc ▸ List.contains_iff_mem.mp h1)
          rcases hm with hi | hj
          · rw [List.contains_iff_mem.mpr hi] at h2; cases h2
          · rw [List.contains_iff_mem.mpr hj] at h3; cases h3
      rw [hcI, hcJ, hnotS]
      rcases hpair0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
        cases I.contains z <;> cases J.contains z <;>
        cases H.isEdge (sInsert z I) <;> cases H.isEdge (sInsert z J) <;> rfl
    have hrem_ne : listSum (subs.erase sub0) termZ ≠ 0 := by
      have hsc_eq : H.sharedComp S = listSum subs termZ := by
        unfold sharedComp; rw [hSc]
      have hsplit := listSum_erase_of_mem hsub0_mem termZ
      unfold R0 at hne0; rw [hM0, hsc_eq, hsplit, hterm0] at hne0
      intro h0; rw [h0] at hne0; omega
    -- Therefore some `sub ∈ subs.erase sub0` has `termZ sub ≠ 0`!
    have hex_sub : ∃ sub ∈ subs.erase sub0, termZ sub ≠ 0 := by
      by_cases h : ∃ sub ∈ subs.erase sub0, termZ sub ≠ 0
      · exact h
      · apply False.elim (hrem_ne (listSum_eq_zero (fun sub hs => by
          by_cases h0 : termZ sub = 0
          · exact h0
          · exact False.elim (h ⟨sub, hs, h0⟩))))
    rcases hex_sub with ⟨sub, hsub_er, htz⟩
    have hsub_ne0 : sub ≠ sub0 := fun he =>
      not_mem_erase_of_nodup ((nodup_powerset hrest_s).filter _) sub0 (he ▸ hsub_er)
    have hsub_in : sub ∈ subs := List.mem_of_mem_erase hsub_er
    have ⟨hsubP, hsubL⟩ := List.mem_filter.mp hsub_in
    have ⟨hsubS, hsubR⟩ := (mem_powerset_iff hrest_s).mp hsubP
    have hsubLen : sub.length = r - 1 := of_decide_eq_true hsubL
    -- Also `termZ sub ≠ 0` gives `z ∈ List.range N`!
    have hex_z : ∃ z ∈ List.range N,
        (!(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))) = true := by
      by_cases h : ∃ z ∈ List.range N,
          (!(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub))) = true
      · exact h
      · apply False.elim (htz (listSum_eq_zero (fun z hz => by
          cases hc : (!(s0 :: rest).contains z && H.isEdge (sInsert z (s0 :: sub)) && H.isEdge (sInsert z (sDiff rest sub)))
          · rfl
          · exact False.elim (h ⟨z, hz, hc⟩))))
    rcases hex_z with ⟨z, hzR, hcond⟩
    have h1 := (Bool.and_eq_true _ _).mp hcond
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hzNotS : z ∉ sUnion I J := by
      intro hm; have hc : (s0 :: rest).contains z = true := List.contains_iff_mem.mpr (hSc ▸ hm)
      rw [hc] at h2; simp at h2
    let J1 := s0 :: sub
    let J2 := sDiff rest sub
    have hJ1s : IsStrict J1 := isStrict_cons_iff.mpr ⟨fun x hx => isStrict_head_lt (hSc ▸ hSs) x (hsubR x hx), hsubS⟩
    have hJ2s : IsStrict J2 := isStrict_sDiff hrest_s
    have hJ1l : J1.length = r := by simp [J1, hsubLen]; omega
    have hJ2l : J2.length = r := by
      have hsiR : sInter rest sub = sub := isStrict_ext (isStrict_sInter hrest_s) hsubS (fun x => by
        rw [mem_sInter]; exact ⟨fun h => h.2, fun hx => ⟨hsubR x hx, hx⟩⟩)
      have hdl := length_sDiff_add_sInter rest sub
      rw [hsiR, hsubLen] at hdl
      have hrl : rest.length = 2 * r - 1 := by rw [hSc] at hSlen; simp at hSlen; omega
      dsimp only [J2]; omega
    have hpart : ∀ x, x ∈ sUnion I J ↔ x ∈ J1 ∨ x ∈ J2 := by
      intro x; change x ∈ S ↔ x ∈ s0 :: sub ∨ x ∈ sDiff rest sub
      rw [hSc, List.mem_cons, List.mem_cons, mem_sDiff]
      constructor
      · intro h; rcases h with rfl | hxR
        · exact Or.inl (Or.inl rfl)
        · by_cases hxs : x ∈ sub
          · exact Or.inl (Or.inr hxs)
          · exact Or.inr ⟨hxR, hxs⟩
      · intro h; rcases h with (rfl | hxs) | ⟨hxR, _⟩
        · exact Or.inl rfl
        · exact Or.inr (hsubR x hxs)
        · exact Or.inr hxR
    have hdisj12 : sInter J1 J2 = [] := by
      apply isStrict_ext (isStrict_sInter hJ1s) isStrict_nil; intro x
      rw [mem_sInter]; simp only [List.not_mem_nil, iff_false, not_and]
      intro h1m h2m
      have ⟨hxR, hxns⟩ := mem_sDiff.mp h2m
      cases List.mem_cons.mp h1m with
      | inl he => exact hs0_not_rest (he ▸ hxR)
      | inr hxs => exact hxns hxs
    have hJ1neI : J1 ≠ I := by
      intro heq
      have hsI : s0 ∈ I := heq ▸ List.mem_cons_self ..
      apply hsub_ne0; dsimp only [sub0]; rw [ite_eq_left hsI]
      apply isStrict_ext hsubS (isStrict_sDiff hI.1); intro x
      rw [mem_sDiff, List.mem_singleton, ← heq, List.mem_cons]
      exact ⟨fun hx => ⟨Or.inr hx, fun h => isStrict_head_not_mem hJ1s (h ▸ hx)⟩,
             fun ⟨h, hne⟩ => h.resolve_left hne⟩
    have hJ1neJ : J1 ≠ J := by
      intro heq
      have hsJ : s0 ∈ J := heq ▸ List.mem_cons_self ..
      have hsI : s0 ∉ I := fun hi => by
        have : s0 ∈ sInter I J := mem_sInter.mpr ⟨hi, hsJ⟩; rw [hdisj] at this; cases this
      apply hsub_ne0; dsimp only [sub0]; rw [ite_eq_right hsI]
      apply isStrict_ext hsubS (isStrict_sDiff hJ.1); intro x
      rw [mem_sDiff, List.mem_singleton, ← heq, List.mem_cons]
      exact ⟨fun hx => ⟨Or.inr hx, fun h => isStrict_head_not_mem hJ1s (h ▸ hx)⟩,
             fun ⟨h, hne⟩ => h.resolve_left hne⟩
    exact ⟨J1, J2, z, hJ1s, hJ2s, hJ1l, hJ2l, hpart, hdisj12, hJ1neI, hJ1neJ,
           List.mem_range.mp hzR, hzNotS, h2.2, h1.2⟩

/-- **Master Membership Theorem (`mem_candRows_of_R0_ne_zero`)**:
    For EVERY pair of rows `I, J ∈ allRows N r` with `2 ≤ |I|, |J| ≤ r`, `I ≠ J`,
    if `H.R0 m I J ≠ 0` then `J ∈ H.candRows I`! -/
theorem mem_candRows_of_R0_ne_zero (m : Int) {I J : List Nat}
    (hI : I ∈ allRows N r) (hJ : J ∈ allRows N r)
    (hI2 : 2 ≤ I.length) (hJ2 : 2 ≤ J.length) (_hne : I ≠ J) (hr0 : H.R0 m I J ≠ 0) :
    J ∈ H.candRows I := by
  have ⟨hIv, hIl⟩ := mem_allRows_iff.mp hI
  have ⟨hJv, hJl⟩ := mem_allRows_iff.mp hJ
  have hr := H.hr
  have hI_in_V1 : ∀ x ∈ I, x ∈ H.hop1Verts I := fun x hx => List.mem_append_left _ hx
  have hV1_in_V2 : ∀ x ∈ H.hop1Verts I, x ∈ H.hop2Verts I := fun x hx => List.mem_append_left _ hx
  -- Helper: split on whether Case 1 (`|I| = r ∧ |J| = r ∧ I ∩ J = ∅ ∧ hasEdge (I ∪ J) = false`) holds!
  by_cases hcase1 : I.length = r ∧ J.length = r ∧ sInter I J = [] ∧ hasEdge H.isEdge (sUnion I J) = false
  · -- **CASE 1**: Use `exists_other_partition_of_R0_disj_efree`!
    rcases H.exists_other_partition_of_R0_disj_efree m hIv hJv hcase1.1 hcase1.2.1 hcase1.2.2.1 hcase1.2.2.2 hr0 with
      ⟨J1, J2, z, hJ1s, hJ2s, hJ1l, hJ2l, hpart, hdisj12, hJ1neI, hJ1neJ, _, hzNotS, hE1, hE2⟩
    -- Notice `(sInter J1 I).length + (sInter J2 I).length = r ≥ 3`, and both are `≥ 1`!
    have hsumI : (sInter J1 I).length + (sInter J2 I).length = r := by
      have hdisjI : sInter (sInter J1 I) (sInter J2 I) = [] := by
        apply isStrict_ext (isStrict_sInter (isStrict_sInter hJ1s)) isStrict_nil; intro x
        rw [mem_sInter, mem_sInter, mem_sInter]; simp only [List.not_mem_nil, iff_false, not_and]
        intro ⟨h1, _⟩ h2 _
        have : x ∈ sInter J1 J2 := mem_sInter.mpr ⟨h1, h2⟩; rw [hdisj12] at this; cases this
      have hunionI : sUnion (sInter J1 I) (sInter J2 I) = I := by
        apply isStrict_ext (isStrict_sUnion (isStrict_sInter hJ2s)) hIv.1; intro x
        rw [mem_sUnion, mem_sInter, mem_sInter]
        constructor
        · intro h; exact h.elim (fun a => a.2) (fun b => b.2)
        · intro hxI
          rcases (hpart x).mp (mem_sUnion.mpr (Or.inl hxI)) with h1 | h2
          · exact Or.inl ⟨h1, hxI⟩
          · exact Or.inr ⟨h2, hxI⟩
      have hu := length_sUnion_add_sInter (isStrict_sInter (B := I) hJ1s) (isStrict_sInter (B := I) hJ2s)
      rw [hunionI, hdisjI, hcase1.1] at hu; simp at hu; exact hu.symm
    have hJ1I_pos : 1 ≤ (sInter J1 I).length := by
      by_cases h0 : (sInter J1 I).length = 0
      · have hnil : sInter J1 I = [] := List.eq_nil_of_length_eq_zero h0
        have hsubJ : ∀ x ∈ J1, x ∈ J := fun x hx => by
          rcases mem_sUnion.mp ((hpart x).mpr (Or.inl hx)) with hxI | hxJ
          · have : x ∈ sInter J1 I := mem_sInter.mpr ⟨hx, hxI⟩; rw [hnil] at this; cases this
          · exact hxJ
        exact False.elim (hJ1neJ (eq_of_subset_length hJ1s hJv.1 hsubJ (by omega)))
      · omega
    have hJ2I_pos : 1 ≤ (sInter J2 I).length := by
      by_cases h0 : (sInter J2 I).length = 0
      · have hnil : sInter J2 I = [] := List.eq_nil_of_length_eq_zero h0
        have hsubI : ∀ x ∈ I, x ∈ J1 := fun x hx => by
          rcases (hpart x).mp (mem_sUnion.mpr (Or.inl hx)) with hx1 | hx2
          · exact hx1
          · have : x ∈ sInter J2 I := mem_sInter.mpr ⟨hx2, hx⟩; rw [hnil] at this; cases this
        exact False.elim (hJ1neI (eq_of_subset_length hIv.1 hJ1s hsubI (by omega)).symm)
      · omega
    have hfinish : ∀ Ja Jb, IsStrict Ja → IsStrict Jb →
        (∀ x, x ∈ sUnion I J ↔ x ∈ Ja ∨ x ∈ Jb) →
        2 ≤ (sInter Ja I).length → 1 ≤ (sInter Jb I).length →
        H.isEdge (sInsert z Ja) = true → H.isEdge (sInsert z Jb) = true →
        J ∈ H.candRows I := by
      intro Ja Jb hJas hJbs hpt ha2 hb1 hEa hEb
      rcases exists_two_distinct_of_len_ge_2 (isStrict_sInter hJas) ha2 with ⟨u, v, hu, hv, huv⟩
      have hu1 := mem_sInter.mp hu; have hv1 := mem_sInter.mp hv
      have hEaV1 : ∀ x ∈ sInsert z Ja, x ∈ H.hop1Verts I :=
        H.mem_hop1_of_pair_in_I hEa hu1.2 hv1.2 huv (mem_sInsert.mpr (Or.inr hu1.1)) (mem_sInsert.mpr (Or.inr hv1.1))
      have hzV1 : z ∈ H.hop1Verts I := hEaV1 z (mem_sInsert.mpr (Or.inl rfl))
      cases hJbI : sInter Jb I with
      | nil => rw [hJbI] at hb1; simp at hb1
      | cons w _ =>
        have hw := mem_sInter.mp (hJbI ▸ List.mem_cons_self ..)
        have hwV1 : w ∈ H.hop1Verts I := hI_in_V1 w hw.2
        have hwz : w ≠ z := fun he => hzNotS (mem_sUnion.mpr (Or.inl (he ▸ hw.2)))
        have hEbV2 : ∀ x ∈ sInsert z Jb, x ∈ H.hop2Verts I :=
          H.mem_hop2_of_pair_in_hop1 hEb hwV1 hzV1 hwz (mem_sInsert.mpr (Or.inr hw.1)) (mem_sInsert.mpr (Or.inl rfl))
        apply List.mem_append_left
        apply mem_chooseSorted_of_subset hJv.1 hJl
        intro x hxJ
        rcases (hpt x).mp (mem_sUnion.mpr (Or.inr hxJ)) with hxJa | hxJb
        · exact hV1_in_V2 x (hEaV1 x (mem_sInsert.mpr (Or.inr hxJa)))
        · exact hEbV2 x (mem_sInsert.mpr (Or.inr hxJb))
    by_cases h12 : 2 ≤ (sInter J1 I).length
    · exact hfinish J1 J2 hJ1s hJ2s hpart h12 hJ2I_pos hE1 hE2
    · exact hfinish J2 J1 hJ2s hJ1s (fun x => by rw [hpart x]; exact ⟨Or.symm, Or.symm⟩) (by omega) hJ1I_pos hE2 hE1
  · -- **NOT CASE 1**: Either `Q1Mat m I J ≠ 0` or `M0 m I J ≠ 0`!
    by_cases hqne : H.Q1Mat m I J ≠ 0
    · -- **CASE 2 (`Q1Mat m I J ≠ 0`, NOT Case 1)**!
      have hex_z : ∃ z ∈ List.range N, H.coeffQ1 m z I * H.coeffQ1 m z J ≠ 0 := by
        by_cases h : ∃ z ∈ List.range N, H.coeffQ1 m z I * H.coeffQ1 m z J ≠ 0
        · exact h
        · apply False.elim (hqne (listSum_eq_zero (fun z hz => by
            by_cases h0 : H.coeffQ1 m z I * H.coeffQ1 m z J = 0
            · exact h0
            · exact False.elim (h ⟨z, hz, h0⟩))))
      rcases hex_z with ⟨z, _, hzprod⟩
      have hcI_ne : H.coeffQ1 m z I ≠ 0 := fun h => hzprod (by rw [h, Int.zero_mul])
      have hcJ_ne : H.coeffQ1 m z J ≠ 0 := fun h => hzprod (by rw [h, Int.mul_zero])
      have hIc : I.length = r ∧ z ∉ I ∧ H.isEdge (sInsert z I) = true := by
        unfold coeffQ1 at hcI_ne
        rw [ite_eq_right (fun h => by rw [h] at hI2; simp at hI2)] at hcI_ne
        by_cases hc : I.length = r ∧ (!I.contains z) = true ∧ H.isEdge (sInsert z I) = true
        · exact ⟨hc.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; simp at hc, hc.2.2⟩
        · rw [ite_eq_right hc] at hcI_ne; exact False.elim (hcI_ne rfl)
      have hJc : J.length = r ∧ z ∉ J ∧ H.isEdge (sInsert z J) = true := by
        unfold coeffQ1 at hcJ_ne
        rw [ite_eq_right (fun h => by rw [h] at hJ2; simp at hJ2)] at hcJ_ne
        by_cases hc : J.length = r ∧ (!J.contains z) = true ∧ H.isEdge (sInsert z J) = true
        · exact ⟨hc.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; simp at hc, hc.2.2⟩
        · rw [ite_eq_right hc] at hcJ_ne; exact False.elim (hcJ_ne rfl)
      rcases exists_two_distinct_of_len_ge_2 hIv.1 hI2 with ⟨u, v, huI, hvI, huv⟩
      have hzV1 : z ∈ H.hop1Verts I :=
        H.mem_hop1_of_pair_in_I hIc.2.2 huI hvI huv
          (mem_sInsert.mpr (Or.inr huI)) (mem_sInsert.mpr (Or.inr hvI)) z (mem_sInsert.mpr (Or.inl rfl))
      by_cases hdisj : sInter I J = []
      · -- Since NOT Case 1 and `|I| = |J| = r` and `I ∩ J = ∅`, we MUST have `hasEdge (I ∪ J) = true`!
        have hedgeS : hasEdge H.isEdge (sUnion I J) = true := by
          cases he : hasEdge H.isEdge (sUnion I J)
          · exact False.elim (hcase1 ⟨hIc.1, hJc.1, hdisj, he⟩)
          · rfl
        rcases (hasEdge_eq_true_iff (isStrict_sUnion hJv.1)).mp hedgeS with ⟨E0, hE0s, hE0sub, hE0e⟩
        have hE0l := (H.edge_valid E0 hE0e).2
        have hsum0 : (sInter E0 I).length + (sInter E0 J).length = r + 1 := by
          have hd0 : sInter (sInter E0 I) (sInter E0 J) = [] := by
            apply isStrict_ext (isStrict_sInter (isStrict_sInter hE0s)) isStrict_nil; intro x
            rw [mem_sInter, mem_sInter, mem_sInter]; simp only [List.not_mem_nil, iff_false, not_and]
            intro ⟨_, hi⟩ _ hj
            have : x ∈ sInter I J := mem_sInter.mpr ⟨hi, hj⟩; rw [hdisj] at this; cases this
          have hu0 : sUnion (sInter E0 I) (sInter E0 J) = E0 := by
            apply isStrict_ext (isStrict_sUnion (isStrict_sInter hE0s)) hE0s; intro x
            rw [mem_sUnion, mem_sInter, mem_sInter]
            constructor
            · intro h; exact h.elim (fun a => a.1) (fun b => b.1)
            · intro hxE
              rcases mem_sUnion.mp (hE0sub x hxE) with hi | hj
              · exact Or.inl ⟨hxE, hi⟩
              · exact Or.inr ⟨hxE, hj⟩
          have hu := length_sUnion_add_sInter (isStrict_sInter (B := I) hE0s) (isStrict_sInter (B := J) hE0s)
          rw [hu0, hd0, hE0l] at hu; simp at hu; exact hu.symm
        have hE0I_le : (sInter E0 I).length ≤ r :=
          Nat.le_trans (length_le_of_subset (isStrict_sInter hE0s) hIv.1 (fun x hx => (mem_sInter.mp hx).2)) hIl
        have hE0J_le : (sInter E0 J).length ≤ r :=
          Nat.le_trans (length_le_of_subset (isStrict_sInter hE0s) hJv.1 (fun x hx => (mem_sInter.mp hx).2)) hJl
        by_cases h2 : 2 ≤ (sInter E0 I).length
        · rcases exists_two_distinct_of_len_ge_2 (isStrict_sInter hE0s) h2 with ⟨a, b, ha, hb, hab⟩
          have ha1 := mem_sInter.mp ha; have hb1 := mem_sInter.mp hb
          have hE0V1 : ∀ x ∈ E0, x ∈ H.hop1Verts I :=
            H.mem_hop1_of_pair_in_I hE0e ha1.2 hb1.2 hab ha1.1 hb1.1
          cases hEJ : sInter E0 J with
          | nil => rw [hEJ] at hsum0; simp at hsum0; omega
          | cons y _ =>
            have hy := mem_sInter.mp (hEJ ▸ List.mem_cons_self ..)
            have hyV1 : y ∈ H.hop1Verts I := hE0V1 y hy.1
            have hyz : y ≠ z := fun he => hJc.2.1 (he ▸ hy.2)
            have hEJV2 := H.mem_hop2_of_pair_in_hop1 hJc.2.2 hyV1 hzV1 hyz
              (mem_sInsert.mpr (Or.inr hy.2)) (mem_sInsert.mpr (Or.inl rfl))
            apply List.mem_append_left
            exact mem_chooseSorted_of_subset hJv.1 hJl (fun x hx => hEJV2 x (mem_sInsert.mpr (Or.inr hx)))
        · -- `(sInter E0 I).length = 1` and `(sInter E0 J).length = r`: `E0 = sInsert x J`, twin of `{x, z}`!
          cases hEI : sInter E0 I with
          | nil => rw [hEI] at hsum0; simp at hsum0; omega
          | cons x tail =>
            have hx := mem_sInter.mp (hEI ▸ List.mem_cons_self ..)
            have hJsubE0 : ∀ w ∈ J, w ∈ E0 := by
              have heqJ : sInter E0 J = J :=
                eq_of_subset_length (isStrict_sInter hE0s) hJv.1 (fun w hw => (mem_sInter.mp hw).2) (by omega)
              intro w hw; exact (mem_sInter.mp (heqJ ▸ hw)).1
            have hxNotJ : x ∉ J := fun hj => by
              have : x ∈ sInter I J := mem_sInter.mpr ⟨hx.2, hj⟩; rw [hdisj] at this; cases this
            have hE0eq : sInsert x J = E0 := by
              apply eq_of_subset_length (isStrict_sInsert hJv.1) hE0s
              · intro w hw
                rcases mem_sInsert.mp hw with rfl | hwJ
                · exact hx.1
                · exact hJsubE0 w hwJ
              · rw [sInsert_length hJv.1, ite_eq_right hxNotJ]; omega
            have hxz : x ≠ z := fun he => hIc.2.1 (he ▸ hx.2)
            apply List.mem_append_right
            exact H.mem_twinRows_of_pair_in_hop1 hJv hJc.1 (hI_in_V1 x hx.2) hzV1 hxz
              hxNotJ hJc.2.1 (hE0eq ▸ hE0e) hJc.2.2
      · -- `sInter I J ≠ []`: pick `w ∈ I ∩ J`, `{w, z} ⊆ sInsert z J`!
        cases hIJ : sInter I J with
        | nil => exact False.elim (hdisj hIJ)
        | cons w _ =>
          have hw := mem_sInter.mp (hIJ ▸ List.mem_cons_self ..)
          have hwz : w ≠ z := fun he => hIc.2.1 (he ▸ hw.1)
          have hEJV2 := H.mem_hop2_of_pair_in_hop1 hJc.2.2 (hI_in_V1 w hw.1) hzV1 hwz
            (mem_sInsert.mpr (Or.inr hw.2)) (mem_sInsert.mpr (Or.inl rfl))
          apply List.mem_append_left
          exact mem_chooseSorted_of_subset hJv.1 hJl (fun x hx => hEJV2 x (mem_sInsert.mpr (Or.inr hx)))
    · -- **CASE 3 (`M0 m I J ≠ 0`, NOT Case 1)**!
      have hmne : H.M0 m I J ≠ 0 := by unfold R0 at hr0; omega
      unfold M0 at hmne
      have hex_K : ∃ K ∈ powerset (sInter I J), H.delta0 m (sUnion (sSymDiff I J) K) ≠ 0 := by
        by_cases h : ∃ K ∈ powerset (sInter I J), H.delta0 m (sUnion (sSymDiff I J) K) ≠ 0
        · exact h
        · apply False.elim (hmne (listSum_eq_zero (fun K hK => by
            by_cases h0 : H.delta0 m (sUnion (sSymDiff I J) K) = 0
            · rw [h0, Int.mul_zero]
            · exact False.elim (h ⟨K, hK, h0⟩))))
      rcases hex_K with ⟨K, hK, hdne⟩
      have ⟨hKs, hKsub⟩ := (mem_powerset_iff (isStrict_sInter hIv.1)).mp hK
      let S := sUnion (sSymDiff I J) K
      have hSs : IsStrict S := isStrict_sUnion hKs
      have hSsubU : ∀ x ∈ S, x ∈ sUnion I J := fun x hx => by
        rcases mem_sUnion.mp hx with hsd | hxk
        · rcases mem_sSymDiff.mp hsd with ⟨hi, _⟩ | ⟨hj, _⟩
          · exact mem_sUnion.mpr (Or.inl hi)
          · exact mem_sUnion.mpr (Or.inr hj)
        · exact mem_sUnion.mpr (Or.inl (mem_sInter.mp (hKsub x hxk)).1)
      have hSlen_le : S.length ≤ 2 * r :=
        Nat.le_trans (length_le_of_subset hSs (isStrict_sUnion hJv.1) hSsubU)
          (Nat.le_trans (length_sUnion_le hIv.1 hJv.1) (by omega))
      have hcond : S.length < 2 * r ∨ hasEdge H.isEdge S = true := by
        by_cases hlt : S.length < 2 * r
        · exact Or.inl hlt
        · right
          have hS2r : S.length = 2 * r := by omega
          have hUlen := length_le_of_subset hSs (isStrict_sUnion hJv.1) hSsubU
          have hUsum := length_sUnion_add_sInter hIv.1 hJv.1
          have hIr : I.length = r := by omega
          have hJr : J.length = r := by omega
          have hdisj : sInter I J = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hSeqU : S = sUnion I J := eq_of_subset_length hSs (isStrict_sUnion hJv.1) hSsubU (by omega)
          cases he : hasEdge H.isEdge S
          · rw [hSeqU] at he; exact False.elim (hcase1 ⟨hIr, hJr, hdisj, he⟩)
          · rfl
      -- By supercharged `delta0_eq_zero_of_isolated`, EVERY `b ∈ S` belongs to some edge `E ⊆ S`!
      have hcov : ∀ b ∈ S, ∃ E, IsStrict E ∧ (∀ x ∈ E, x ∈ S) ∧ H.isEdge E = true ∧ b ∈ E := by
        intro b hb
        by_cases h : ∃ E, IsStrict E ∧ (∀ x ∈ E, x ∈ S) ∧ H.isEdge E = true ∧ b ∈ E
        · exact h
        · apply False.elim (hdne (H.delta0_eq_zero_of_isolated m hSs hSlen_le hcond hb (fun E hEs hES hEe hbE =>
            h ⟨E, hEs, hES, hEe, hbE⟩)))
      -- Helper: any edge `E ⊆ S` with `(sInter E I).length ≤ 1` forces `|J| = r`, `I ∩ J = ∅`, and `E = sInsert x J`!
      have hsmall_edge : ∀ E, IsStrict E → (∀ x ∈ E, x ∈ S) → H.isEdge E = true →
          (sInter E I).length ≤ 1 →
          J.length = r ∧ sInter I J = [] ∧ ∃ x ∈ I, x ∉ J ∧ E = sInsert x J := by
        intro E hEs hES hEe hle1
        have hEl := (H.edge_valid E hEe).2
        have hEU : ∀ x ∈ E, x ∈ sUnion I J := fun x hx => hSsubU x (hES x hx)
        have hsumE : (sInter E (sDiff I J)).length + (sInter E J).length = r + 1 := by
          have hd : sInter (sInter E (sDiff I J)) (sInter E J) = [] := by
            apply isStrict_ext (isStrict_sInter (isStrict_sInter hEs)) isStrict_nil; intro x
            rw [mem_sInter, mem_sInter, mem_sInter, mem_sDiff]
            simp only [List.not_mem_nil, iff_false, not_and]
            intro ⟨_, _, hnj⟩ _ hj; exact hnj hj
          have hu : sUnion (sInter E (sDiff I J)) (sInter E J) = E := by
            apply isStrict_ext (isStrict_sUnion (isStrict_sInter hEs)) hEs; intro x
            rw [mem_sUnion, mem_sInter, mem_sInter, mem_sDiff]
            constructor
            · intro h; exact h.elim (fun a => a.1) (fun b => b.1)
            · intro hxE
              by_cases hxj : x ∈ J
              · exact Or.inr ⟨hxE, hxj⟩
              · exact Or.inl ⟨hxE, (mem_sUnion.mp (hEU x hxE)).resolve_right hxj, hxj⟩
          have h1 := length_sUnion_add_sInter (isStrict_sInter (B := sDiff I J) hEs) (isStrict_sInter (B := J) hEs)
          rw [hu, hd, hEl] at h1; simp at h1; exact h1.symm
        have hd_le_I : (sInter E (sDiff I J)).length ≤ (sInter E I).length :=
          length_le_of_subset (isStrict_sInter hEs) (isStrict_sInter hEs) (fun x hx => by
            have ⟨he, hd⟩ := mem_sInter.mp hx; exact mem_sInter.mpr ⟨he, (mem_sDiff.mp hd).1⟩)
        have hEJ_le : (sInter E J).length ≤ J.length :=
          length_le_of_subset (isStrict_sInter hEs) hJv.1 (fun x hx => (mem_sInter.mp hx).2)
        have hJr : J.length = r := by omega
        have hEJ_eq : sInter E J = J := eq_of_subset_length (isStrict_sInter hEs) hJv.1
          (fun x hx => (mem_sInter.mp hx).2) (by omega)
        have hJsubE : ∀ w ∈ J, w ∈ E := fun w hw => (mem_sInter.mp (hEJ_eq ▸ hw)).1
        -- Since `(sInter E (sDiff I J)).length = 1 = (sInter E I).length`, `sInter E (sInter I J) = []` ⇒ `I ∩ J = ∅`!
        have hEI_eq_d : sInter E (sDiff I J) = sInter E I :=
          eq_of_subset_length (isStrict_sInter hEs) (isStrict_sInter hEs)
            (fun x hx => let ⟨he, hd⟩ := mem_sInter.mp hx; mem_sInter.mpr ⟨he, (mem_sDiff.mp hd).1⟩) (by omega)
        have hdisj : sInter I J = [] := by
          apply isStrict_ext (isStrict_sInter hIv.1) isStrict_nil; intro x
          rw [mem_sInter]; simp only [List.not_mem_nil, iff_false, not_and]
          intro hi hj
          have hxe : x ∈ E := hJsubE x hj
          have hxd : x ∈ sInter E (sDiff I J) := hEI_eq_d.symm ▸ mem_sInter.mpr ⟨hxe, hi⟩
          exact (mem_sDiff.mp (mem_sInter.mp hxd).2).2 hj
        cases hEdc : sInter E (sDiff I J) with
        | nil => rw [hEdc] at hsumE; simp at hsumE; omega
        | cons x _ =>
          have hx := mem_sInter.mp (hEdc ▸ List.mem_cons_self ..)
          have hxd := mem_sDiff.mp hx.2
          have hEeq : E = sInsert x J := by
            symm; apply eq_of_subset_length (isStrict_sInsert hJv.1) hEs
            · intro w hw
              rcases mem_sInsert.mp hw with rfl | hwJ
              · exact hx.1
              · exact hJsubE w hwJ
            · rw [sInsert_length hJv.1, ite_eq_right hxd.2]; omega
          exact ⟨hJr, hdisj, x, hxd.1, hxd.2, hEeq⟩
      by_cases hsmall : ∃ E1, IsStrict E1 ∧ (∀ x ∈ E1, x ∈ S) ∧ H.isEdge E1 = true ∧ (sInter E1 I).length ≤ 1
      · -- **SUBCASE 3b**: `E1 = sInsert x J`, `I ∩ J = ∅`, pick `x' ∈ I \ {x}` (exists since `|I| ≥ 2`)!
        rcases hsmall with ⟨E1, hE1s, hE1S, hE1e, hE1le1⟩
        rcases hsmall_edge E1 hE1s hE1S hE1e hE1le1 with ⟨hJr, hdisj, x, hxI, hxNotJ, hE1eq⟩
        rcases exists_two_distinct_of_len_ge_2 hIv.1 hI2 with ⟨a, b, haI, hbI, hab⟩
        have hex_x' : ∃ x' ∈ I, x' ≠ x := if hax : a = x then ⟨b, hbI, fun h => hab (hax.trans h.symm)⟩ else ⟨a, haI, hax⟩
        rcases hex_x' with ⟨x', hx'I, hx'ne⟩
        have hx'NotJ : x' ∉ J := fun hj => by
          have : x' ∈ sInter I J := mem_sInter.mpr ⟨hx'I, hj⟩; rw [hdisj] at this; cases this
        have hx'S : x' ∈ S := mem_sUnion.mpr (Or.inl (mem_sSymDiff.mpr (Or.inl ⟨hx'I, hx'NotJ⟩)))
        rcases hcov x' hx'S with ⟨E2, hE2s, hE2S, hE2e, hx'E2⟩
        by_cases hE2le1 : (sInter E2 I).length ≤ 1
        · rcases hsmall_edge E2 hE2s hE2S hE2e hE2le1 with ⟨_, _, x2, hx2I, hx2NotJ, hE2eq⟩
          have hx2_eq : x2 = x' := by
            have hm : x' ∈ sInsert x2 J := hE2eq ▸ hx'E2
            exact ((mem_sInsert.mp hm).resolve_right hx'NotJ).symm
          subst hx2_eq
          apply List.mem_append_right
          exact H.mem_twinRows_of_pair_in_hop1 hJv hJr (hI_in_V1 x hxI) (hI_in_V1 x2 hx2I) hx'ne.symm
            hxNotJ hx2NotJ (hE1eq ▸ hE1e) (hE2eq ▸ hE2e)
        · -- `(sInter E2 I).length ≥ 2`: `E2 ⊆ V1`, pick `y ∈ E2 ∩ J`, `{x, y} ⊆ E1` → `E1 ⊆ V2`!
          rcases exists_two_distinct_of_len_ge_2 (isStrict_sInter hE2s : IsStrict (sInter E2 I)) (by omega) with ⟨u, v, hu, hv, huv⟩
          have hu1 := mem_sInter.mp hu; have hv1 := mem_sInter.mp hv
          have hE2V1 : ∀ w ∈ E2, w ∈ H.hop1Verts I :=
            H.mem_hop1_of_pair_in_I hE2e hu1.2 hv1.2 huv hu1.1 hv1.1
          have hE2J_pos : 1 ≤ (sInter E2 J).length := by
            by_cases h0 : (sInter E2 J).length = 0
            · have hnil : sInter E2 J = [] := List.eq_nil_of_length_eq_zero h0
              have hsubI : ∀ w ∈ E2, w ∈ I := fun w hw =>
                (mem_sUnion.mp (hSsubU w (hE2S w hw))).resolve_right (fun hj => by
                  have : w ∈ sInter E2 J := mem_sInter.mpr ⟨hw, hj⟩; rw [hnil] at this; cases this)
              have hle := length_le_of_subset hE2s hIv.1 hsubI
              have hEl := (H.edge_valid E2 hE2e).2; omega
            · omega
          cases hEJ2 : sInter E2 J with
          | nil => rw [hEJ2] at hE2J_pos; simp at hE2J_pos
          | cons y _ =>
            have hy := mem_sInter.mp (hEJ2 ▸ List.mem_cons_self ..)
            have hxy : x ≠ y := fun he => hxNotJ (he ▸ hy.2)
            have hE1V2 := H.mem_hop2_of_pair_in_hop1 (hE1eq ▸ hE1e) (hI_in_V1 x hxI) (hE2V1 y hy.1) hxy
              (mem_sInsert.mpr (Or.inl rfl)) (mem_sInsert.mpr (Or.inr hy.2))
            apply List.mem_append_left
            exact mem_chooseSorted_of_subset hJv.1 hJl (fun w hw => hE1V2 w (mem_sInsert.mpr (Or.inr hw)))
      · -- **SUBCASE 3a**: EVERY edge `E ⊆ S` meets `I` in `≥ 2` → EVERY vertex of `J` lies in `V1 ⊆ V2`!
        apply List.mem_append_left
        apply mem_chooseSorted_of_subset hJv.1 hJl
        intro y hyJ
        by_cases hyI : y ∈ I
        · exact hV1_in_V2 y (hI_in_V1 y hyI)
        · have hyS : y ∈ S := mem_sUnion.mpr (Or.inl (mem_sSymDiff.mpr (Or.inr ⟨hyJ, hyI⟩)))
          rcases hcov y hyS with ⟨E, hEs, hES, hEe, hyE⟩
          have hge2 : 2 ≤ (sInter E I).length := by
            by_cases hle1 : (sInter E I).length ≤ 1
            · exact False.elim (hsmall ⟨E, hEs, hES, hEe, hle1⟩)
            · omega
          rcases exists_two_distinct_of_len_ge_2 (isStrict_sInter hEs) hge2 with ⟨u, v, hu, hv, huv⟩
          have hu1 := mem_sInter.mp hu; have hv1 := mem_sInter.mp hv
          exact hV1_in_V2 y (H.mem_hop1_of_pair_in_I hEe hu1.2 hv1.2 huv hu1.1 hv1.1 y hyE)

/-! ## Section 6. Pure-Integer Weighted Gershgorin & Master Theorem (`lasserre_critical_diagonal_all_r`) -/

/-- Explicit integer parameter `q(r, Δ2, Δpt)` and denominator base `m = q^2 + 1`. -/
def qParam (r Δ2 Δpt : Nat) : Int :=
  (candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1) + (Δ2 : Int) + 2

def mParam (r Δ2 Δpt : Nat) : Int :=
  (qParam r Δ2 Δpt) ^ 2 + 1

theorem qParam_pos (r Δ2 Δpt : Nat) : 2 ≤ qParam r Δ2 Δpt := by
  unfold qParam
  have h1 : (0 : Int) ≤ (candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
  have h2 : (0 : Int) ≤ (Δ2 : Int) := Int.natCast_nonneg _
  omega

theorem mParam_ge_5 (r Δ2 Δpt : Nat) : 5 ≤ mParam r Δ2 Δpt := by
  unfold mParam
  have hq := qParam_pos r Δ2 Δpt
  have hsq : (4 : Int) ≤ (qParam r Δ2 Δpt) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]
    have := Int.mul_le_mul hq hq (by decide) (by omega); omega
  omega

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos hx n) hx

theorem int_pow_mono_exp {x : Int} (hx : 1 ≤ x) {a b : Nat} (hab : a ≤ b) : x ^ a ≤ x ^ b := by
  have hk : b = a + (b - a) := by omega
  rw [hk, Int.pow_add]
  have hp : 1 ≤ x ^ (b - a) := by
    have hge : ∀ k : Nat, 1 ≤ x ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_le_mul ih hx (by decide) (by omega)
    exact hge (b - a)
  have ha : 0 ≤ x ^ a := Int.pow_nonneg (by omega)
  have := Int.mul_le_mul_of_nonneg_left hp ha
  simpa using this

/-- **Uniform Weighted Off-Diagonal Entry Bound**:
    For `m = q^2 + 1` with `q ≥ 2`, `(Δ2 : Int) ≤ q^2`, and ANY `A ≠ B` (`2 ≤ |A|, |B| ≤ r`),
      `q^(r - |B|) * |R_0(A, B)| ≤ 2^(3r + 1) * q^(r + |A| + 1)`. -/
theorem R0_off_diag_weighted_bound {q : Int} (hq : 2 ≤ q) (hΔq : (Δ2 : Int) ≤ q ^ 2)
    {A B : List Nat} (hA : ValidSub N A) (hB : ValidSub N B)
    (hA2 : 2 ≤ A.length) (hAl : A.length ≤ r)
    (hB2 : 2 ≤ B.length) (hBl : B.length ≤ r) (hne : A ≠ B) :
    let m : Int := q ^ 2 + 1
    q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int) ≤
    (2 : Int) ^ (3 * r + 1) * q ^ (r + A.length + 1) := by
  intro m
  have hm1 : m - 1 = q ^ 2 := by dsimp only [m]; omega
  have hm_ge2 : 2 ≤ m := by
    have hsq : (4 : Int) ≤ q ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; have := Int.mul_le_mul hq hq (by decide) (by omega); omega
    dsimp only [m]; omega
  have hq_nn : 0 ≤ q := by omega
  have hq2_nn : 0 ≤ q ^ 2 := Int.pow_nonneg hq_nn
  let C := sInter A B
  let D := sSymDiff A B
  have hCl : C.length ≤ r := Nat.le_trans (length_le_of_subset (isStrict_sInter hA.1) hA.1 (fun x hx => (mem_sInter.mp hx).1)) hAl
  -- Since `A ≠ B`, `|D| ≥ 1`, so `2 * |C| ≤ |A| + |B| - 1`!
  have hDpos : 1 ≤ D.length := by
    by_cases h0 : D.length = 0
    · have hnil : D = [] := List.eq_nil_of_length_eq_zero h0
      apply False.elim (hne (isStrict_ext hA.1 hB.1 (fun x => by
        constructor
        · intro ha
          by_cases hb : x ∈ B
          · exact hb
          · have : x ∈ D := mem_sSymDiff.mpr (Or.inl ⟨ha, hb⟩); rw [hnil] at this; cases this
        · intro hb
          by_cases ha : x ∈ A
          · exact ha
          · have : x ∈ D := mem_sSymDiff.mpr (Or.inr ⟨hb, ha⟩); rw [hnil] at this; cases this)))
    · omega
  have h2C_le : 2 * C.length + 1 ≤ A.length + B.length := by
    have := length_sSymDiff_eq hA.1 hB.1; dsimp only [C, D] at hDpos ⊢; omega
  -- Step 1: Bound `|M0 m A B| ≤ 2^(3r) * q^(2|C| + 2)`!
  have hM0_abs : (Int.natAbs (H.M0 m A B) : Int) ≤ (2 : Int) ^ (3 * r) * q ^ (2 * C.length + 2) := by
    unfold M0
    have h1 := natAbs_listSum_le (powerset C) (fun K =>
      (m - 1) ^ (C.length - K.length) * (m - 2) ^ K.length * H.delta0 m (sUnion D K))
    have h2 : listSum (powerset C) (fun K =>
        (Int.natAbs ((m - 1) ^ (C.length - K.length) * (m - 2) ^ K.length * H.delta0 m (sUnion D K)) : Int)) ≤
      listSum (powerset C) (fun _ => q ^ (2 * C.length) * ((2 : Int) ^ (2 * r) * q ^ 2)) := by
      apply listSum_le; intro K hK
      have ⟨hKs, hKC⟩ := (mem_powerset_iff (isStrict_sInter hA.1)).mp hK
      have hKle : K.length ≤ C.length := length_le_of_subset hKs (isStrict_sInter hA.1) hKC
      rw [natAbs_mul_eq, natAbs_mul_eq]
      have hp1_nn : 0 ≤ (m - 1) ^ (C.length - K.length) := Int.pow_nonneg (by omega)
      have hp2_nn : 0 ≤ (m - 2) ^ K.length := Int.pow_nonneg (by omega)
      have hp1_abs : (Int.natAbs ((m - 1) ^ (C.length - K.length)) : Int) = (m - 1) ^ (C.length - K.length) := by
        have := abs_int_def ((m - 1) ^ (C.length - K.length)); rw [ite_eq_left hp1_nn] at this; exact this
      have hp2_abs : (Int.natAbs ((m - 2) ^ K.length) : Int) = (m - 2) ^ K.length := by
        have := abs_int_def ((m - 2) ^ K.length); rw [ite_eq_left hp2_nn] at this; exact this
      rw [hp1_abs, hp2_abs]
      have hm2_le : (m - 2) ^ K.length ≤ (m - 1) ^ K.length := by
        have hpow_le : ∀ (a b : Int) (n : Nat), 0 ≤ a → a ≤ b → a ^ n ≤ b ^ n := by
          intro a b n ha hab; induction n with
          | zero => simp
          | succ n ih => rw [Int.pow_succ, Int.pow_succ]; exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (by omega))
        exact hpow_le (m - 2) (m - 1) K.length (by omega) (by omega)
      have hcoef : (m - 1) ^ (C.length - K.length) * (m - 2) ^ K.length ≤ q ^ (2 * C.length) := by
        have hmul := Int.mul_le_mul_of_nonneg_left hm2_le hp1_nn
        rw [← Int.pow_add, Nat.sub_add_cancel hKle] at hmul
        have hqpow : (m - 1) ^ C.length = q ^ (2 * C.length) := by
          rw [hm1]
          induction C.length with
          | zero => simp
          | succ n ih =>
            rw [Int.pow_succ, ih, show 2 * (n + 1) = 2 * n + 2 by omega, Int.pow_add]
        rw [hqpow] at hmul; exact hmul
      have hDKv : ValidSub N (sUnion D K) := by
        refine ⟨isStrict_sUnion hKs, fun x hx => ?_⟩
        rcases mem_sUnion.mp hx with hsd | hxk
        · rcases mem_sSymDiff.mp hsd with ⟨ha, _⟩ | ⟨hb, _⟩
          · exact hA.2 x ha
          · exact hB.2 x hb
        · exact hA.2 x (mem_sInter.mp (hKC x hxk)).1
      have hDKl : (sUnion D K).length ≤ 2 * r := by
        have hsubU : ∀ x ∈ sUnion D K, x ∈ sUnion A B := fun x hx => by
          rcases mem_sUnion.mp hx with hsd | hxk
          · rcases mem_sSymDiff.mp hsd with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact mem_sUnion.mpr (Or.inl ha)
            · exact mem_sUnion.mpr (Or.inr hb)
          · exact mem_sUnion.mpr (Or.inl (mem_sInter.mp (hKC x hxk)).1)
        exact Nat.le_trans (length_le_of_subset hDKv.1 (isStrict_sUnion hB.1) hsubU)
          (Nat.le_trans (length_sUnion_le hA.1 hB.1) (by omega))
      have hd_abs := H.delta0_abs_le (m := m) (by omega) (by rw [hm1]; exact hΔq) hDKv hDKl
      rw [hm1] at hd_abs
      exact Int.mul_le_mul hcoef hd_abs (Int.natCast_nonneg _) (Int.pow_nonneg hq_nn)
    rw [listSum_const, length_powerset] at h2
    have h2C : ((2 ^ C.length : Nat) : Int) ≤ (2 : Int) ^ r := by
      have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hCl); simpa using this
    have hRHS_nn : 0 ≤ q ^ (2 * C.length) * ((2 : Int) ^ (2 * r) * q ^ 2) :=
      Int.mul_nonneg (Int.pow_nonneg hq_nn) (Int.mul_nonneg (Int.pow_nonneg (by decide)) hq2_nn)
    have h3 := Int.mul_le_mul_of_nonneg_right h2C hRHS_nn
    have hrearr : (2 : Int) ^ r * (q ^ (2 * C.length) * ((2 : Int) ^ (2 * r) * q ^ 2)) =
        (2 : Int) ^ (3 * r) * q ^ (2 * C.length + 2) := by
      rw [show 3 * r = r + 2 * r by omega, Int.pow_add, Int.pow_add]; ac_rfl
    rw [hrearr] at h3
    change (Int.natAbs (listSum (powerset C) (fun K =>
      (m - 1) ^ (C.length - K.length) * (m - 2) ^ K.length * H.delta0 m (sUnion D K))) : Int) ≤ _
    have h2' : listSum (powerset C) (fun K =>
        (Int.natAbs ((m - 1) ^ (C.length - K.length) * (m - 2) ^ K.length * H.delta0 m (sUnion D K)) : Int)) ≤
      (2 : Int) ^ C.length * (q ^ (2 * C.length) * ((2 : Int) ^ (2 * r) * q ^ 2)) := by
      simpa using h2
    omega
  -- Step 2: Bound `|Q1Mat m A B| ≤ Δ2 ≤ q^2 ≤ q^(2|C| + 2)`!
  have hQ1_abs : (Int.natAbs (H.Q1Mat m A B) : Int) ≤ q ^ (2 * C.length + 2) := by
    have hnn := H.Q1Mat_nonneg_of_ge2 m hA2 hB2
    have habs := abs_int_def (H.Q1Mat m A B)
    rw [ite_eq_left hnn] at habs; rw [habs]
    have hle1 := H.Q1Mat_le_delta2 m hA hA2 hB2
    have hle2 := int_pow_mono_exp (by omega : 1 ≤ q) (show 2 ≤ 2 * C.length + 2 by omega)
    omega
  -- Step 3: Combine `|R0| ≤ |M0| + |Q1| ≤ 2^(3r + 1) * q^(2|C| + 2)` and multiply by `q^(r - |B|)`!
  have hR0_abs : (Int.natAbs (H.R0 m A B) : Int) ≤ (2 : Int) ^ (3 * r + 1) * q ^ (2 * C.length + 2) := by
    have hsub := natAbs_sub_le (H.M0 m A B) (H.Q1Mat m A B)
    have h2p : (2 : Int) ^ (3 * r + 1) = (2 : Int) ^ (3 * r) + (2 : Int) ^ (3 * r) := by
      rw [Int.pow_succ]; omega
    have h1le : (1 : Int) ≤ (2 : Int) ^ (3 * r) := int_pow_mono_exp (by decide) (Nat.zero_le _)
    have hq_mul : q ^ (2 * C.length + 2) ≤ (2 : Int) ^ (3 * r) * q ^ (2 * C.length + 2) := by
      have := Int.mul_le_mul_of_nonneg_right h1le (Int.pow_nonneg (m := 2 * C.length + 2) hq_nn); simpa using this
    unfold R0
    rw [h2p, Int.add_mul]; omega
  have hmul := Int.mul_le_mul_of_nonneg_left hR0_abs (Int.pow_nonneg hq_nn : 0 ≤ q ^ (r - B.length))
  have hre : q ^ (r - B.length) * ((2 : Int) ^ (3 * r + 1) * q ^ (2 * C.length + 2)) =
      (2 : Int) ^ (3 * r + 1) * q ^ ((r - B.length) + (2 * C.length + 2)) := by
    calc q ^ (r - B.length) * ((2 : Int) ^ (3 * r + 1) * q ^ (2 * C.length + 2))
        = (2 : Int) ^ (3 * r + 1) * (q ^ (r - B.length) * q ^ (2 * C.length + 2)) := by ac_rfl
      _ = (2 : Int) ^ (3 * r + 1) * q ^ ((r - B.length) + (2 * C.length + 2)) := by rw [← Int.pow_add]
  rw [hre] at hmul
  have hexp_le : (r - B.length) + (2 * C.length + 2) ≤ r + A.length + 1 := by omega
  have hmono := Int.mul_le_mul_of_nonneg_left
    (int_pow_mono_exp (by omega : 1 ≤ q) hexp_le) (Int.pow_nonneg (by decide) : (0 : Int) ≤ (2 : Int) ^ (3 * r + 1))
  omega

/-- **Row-by-Row Weighted Gershgorin Dominance**:
    At `q = qParam r Δ2 Δpt`, `m = q^2 + 1`, for EVERY row `A ∈ allRows N r` with `2 ≤ |A|`,
      `q^|A| * ∑_{B ≠ A} q^(r - |B|) |R_0(A, B)| ≤ q^r * R_0(A, A)`. -/
theorem row_gershgorin_bound {A : List Nat} (hA : A ∈ allRows N r) (hA2 : 2 ≤ A.length) :
    let q := qParam r Δ2 Δpt
    let m := mParam r Δ2 Δpt
    q ^ A.length * listSum (allRows N r) (fun B =>
      if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)) ≤
    q ^ r * H.R0 m A A := by
  intro q m
  have ⟨hAv, hAl⟩ := mem_allRows_iff.mp hA
  have hq2 : 2 ≤ q := qParam_pos r Δ2 Δpt
  have hq_nn : 0 ≤ q := by omega
  have hΔq : (Δ2 : Int) ≤ q ^ 2 := by
    have h1 : (Δ2 : Int) ≤ q := by
      dsimp only [q]; unfold qParam
      have := Int.mul_nonneg (Int.natCast_nonneg (candBound r Δ2 Δpt)) (Int.pow_nonneg (by decide) : (0 : Int) ≤ (2 : Int) ^ (3 * r + 1))
      omega
    have h2 : q ≤ q ^ 2 := by
      have := int_pow_mono_exp (by omega : 1 ≤ q) (show 1 ≤ 2 by decide); rw [Int.pow_one] at this; exact this
    omega
  -- Apply `listSum_le_cover` using `C := H.candRows A`!
  let f : List Nat → Int := fun B =>
    if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)
  have hcov_sum : listSum (allRows N r) f ≤
      ((H.candRows A).length : Int) * ((2 : Int) ^ (3 * r + 1) * q ^ (r + A.length + 1)) := by
    apply listSum_le_cover (nodup_allRows N r)
    · intro B _; dsimp only [f]
      split
      · decide
      · exact Int.mul_nonneg (Int.pow_nonneg hq_nn) (Int.natCast_nonneg _)
    · intro B hB hfne
      have ⟨hBv, hBl⟩ := mem_allRows_iff.mp hB
      have hBA : B ≠ A := fun he => hfne (by dsimp only [f]; rw [ite_eq_left he])
      have hr0_ne : H.R0 m A B ≠ 0 := fun hz => hfne (by dsimp only [f]; rw [ite_eq_right hBA, hz]; simp)
      have hB2 : 2 ≤ B.length := by
        cases hBc : B with
        | nil =>
          have := H.R0_ne_empty m hAv.1 (by intro h; rw [h] at hA2; simp at hA2) hAl
          rw [hBc] at hr0_ne; exact False.elim (hr0_ne this)
        | cons z rest =>
          cases hrc : rest with
          | nil =>
            have hzN : z < N := hBv.2 z (hBc ▸ List.mem_cons_self ..)
            have := H.R0_all_singleton m hAv hAl hzN
            rw [hBc, hrc] at hr0_ne; exact False.elim (hr0_ne this)
          | cons _ _ => simp
      exact H.mem_candRows_of_R0_ne_zero m hA hB hA2 hB2 (fun h => hBA h.symm) hr0_ne
    · intro B hB
      have ⟨hBv, hBl⟩ := mem_allRows_iff.mp hB
      dsimp only [f]
      by_cases hBA : B = A
      · rw [ite_eq_left hBA]
        exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg hq_nn)
      · rw [ite_eq_right hBA]
        by_cases hB2 : 2 ≤ B.length
        · exact H.R0_off_diag_weighted_bound hq2 hΔq hAv hBv hA2 hAl hB2 hBl (fun h => hBA h.symm)
        · have hr0_z : H.R0 m A B = 0 := by
            cases hBc : B with
            | nil => exact H.R0_ne_empty m hAv.1 (by intro h; rw [h] at hA2; simp at hA2) hAl
            | cons z rest =>
              cases hrc : rest with
              | nil => exact H.R0_all_singleton m hAv hAl (hBv.2 z (hBc ▸ List.mem_cons_self ..))
              | cons _ _ => rw [hBc, hrc] at hB2; simp at hB2
          rw [hr0_z]; simp
          exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg hq_nn)
    · exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg hq_nn)
  have hclen : ((H.candRows A).length : Int) ≤ (candBound r Δ2 Δpt : Int) :=
    Int.ofNat_le.mpr (H.length_candRows_le hAv hAl)
  have hbound1 : listSum (allRows N r) f ≤
      ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + A.length + 1) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hclen
      (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg hq_nn) :
        0 ≤ (2 : Int) ^ (3 * r + 1) * q ^ (r + A.length + 1))
    have hre : (candBound r Δ2 Δpt : Int) * ((2 : Int) ^ (3 * r + 1) * q ^ (r + A.length + 1)) =
        ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + A.length + 1) := by ac_rfl
    rw [hre] at hmul; omega
  have hLHS : q ^ A.length * listSum (allRows N r) f ≤
      ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + 2 * A.length + 1) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hbound1 (Int.pow_nonneg hq_nn : 0 ≤ q ^ A.length)
    have hre : q ^ A.length * (((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + A.length + 1)) =
        ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + 2 * A.length + 1) := by
      have hexp : A.length + (r + A.length + 1) = r + 2 * A.length + 1 := by omega
      calc q ^ A.length * (((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + A.length + 1))
          = ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * (q ^ A.length * q ^ (r + A.length + 1)) := by ac_rfl
        _ = ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (A.length + (r + A.length + 1)) := by rw [← Int.pow_add]
        _ = ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) * q ^ (r + 2 * A.length + 1) := by rw [hexp]
    rw [hre] at hmul; exact hmul
  -- Lower bound `q^r * R0 m A A ≥ q^(r + 2|A| + 2) - Δ2 * q^r`!
  have hdiag : q ^ (r + 2 * A.length + 2) - (Δ2 : Int) * q ^ r ≤ q ^ r * H.R0 m A A := by
    have hm0 := H.M0_diag_eq m hAv.1 hAl
    have hq1 := H.Q1Mat_le_delta2 m hAv hA2 hA2
    have hpow : (m - 1) ^ (A.length + 1) = q ^ (2 * A.length + 2) := by
      have hm1 : m - 1 = q ^ 2 := by dsimp only [m, q]; unfold mParam; omega
      rw [hm1]
      have hsq : ∀ k : Nat, (q ^ 2) ^ k = q ^ (2 * k) := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Int.pow_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add]
      rw [hsq (A.length + 1)]
      exact congrArg (q ^ ·) (by omega)
    have hr0_ge : q ^ (2 * A.length + 2) - (Δ2 : Int) ≤ H.R0 m A A := by
      unfold R0; rw [hm0, hpow]; omega
    have hmul := Int.mul_le_mul_of_nonneg_left hr0_ge (Int.pow_nonneg hq_nn : 0 ≤ q ^ r)
    rw [Int.mul_sub, ← Int.pow_add, show r + (2 * A.length + 2) = r + 2 * A.length + 2 by omega,
        Int.mul_comm (q ^ r) (Δ2 : Int)] at hmul
    exact hmul
  -- Compare `(candBound * 2^(3r+1)) * q^(r + 2|A| + 1)` vs `q^(r + 2|A| + 2) - Δ2 * q^r`!
  have hΔ_le : (Δ2 : Int) * q ^ r ≤ (Δ2 : Int) * q ^ (r + 2 * A.length + 1) :=
    Int.mul_le_mul_of_nonneg_left (int_pow_mono_exp (by omega : 1 ≤ q) (by omega)) (Int.natCast_nonneg Δ2)
  have hq_exp : q ^ (r + 2 * A.length + 2) = q * q ^ (r + 2 * A.length + 1) := by
    rw [show r + 2 * A.length + 2 = (r + 2 * A.length + 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hcoef_le : ((candBound r Δ2 Δpt : Int) * (2 : Int) ^ (3 * r + 1)) + (Δ2 : Int) ≤ q := by
    dsimp only [q]; unfold qParam; omega
  have hfin := Int.mul_le_mul_of_nonneg_right hcoef_le (Int.pow_nonneg hq_nn : 0 ≤ q ^ (r + 2 * A.length + 1))
  rw [Int.add_mul, ← hq_exp] at hfin
  change q ^ A.length * listSum (allRows N r) f ≤ q ^ r * H.R0 m A A
  omega

/-- **Residual Quadratic Form Positivity (`quadR0_nonneg`)**:
    `0 ≤ ∑_{A, B ∈ allRows N r} u A * u B * R_0(A, B)` for EVERY vector `u`! -/
theorem quadR0_nonneg (u : List Nat → Int) :
    let m := mParam r Δ2 Δpt
    0 ≤ listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.R0 m A B)) := by
  intro m
  let q := qParam r Δ2 Δpt
  have hq2 : 2 ≤ q := qParam_pos r Δ2 Δpt
  have hQpos : 0 < 2 * q ^ r := by have := int_pow_pos (by omega : 0 < q) r; omega
  let S := listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.R0 m A B))
  -- Prove `0 ≤ 2 * q^r * S` by applying `weighted_cauchy_schwarz` to every off-diagonal pair `(A, B)`!
  have hmul_nn : 0 ≤ 2 * q ^ r * S := by
    have hsplit : 2 * q ^ r * S =
        listSum (allRows N r) (fun A => 2 * q ^ r * (u A * u A * H.R0 m A A)) +
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          if B = A then 0 else 2 * q ^ r * (u A * u B * H.R0 m A B))) := by
      dsimp only [S]
      rw [← listSum_mul_left, ← listSum_add]
      apply listSum_congr; intro A hA
      rw [← listSum_mul_left]
      have hrow : listSum (allRows N r) (fun B => 2 * q ^ r * (u A * u B * H.R0 m A B)) =
          listSum (allRows N r) (fun B =>
            (if B = A then 2 * q ^ r * (u A * u B * H.R0 m A B) else 0) +
            (if B = A then 0 else 2 * q ^ r * (u A * u B * H.R0 m A B))) := by
        apply listSum_congr; intro B _
        by_cases hBA : B = A <;> simp [hBA]
      rw [hrow, listSum_add, listSum_single (nodup_allRows N r) hA (fun B => 2 * q ^ r * (u A * u B * H.R0 m A B))]
    -- Lower-bound every off-diagonal term `(A, B)` by `weighted_cauchy_schwarz`!
    have hoff_ge :
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          if B = A then 0
          else -((Int.natAbs (H.R0 m A B) : Int) *
            (q ^ (r - B.length) * q ^ A.length * (u A * u A) +
             q ^ (r - A.length) * q ^ B.length * (u B * u B))))) ≤
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          if B = A then 0 else 2 * q ^ r * (u A * u B * H.R0 m A B))) := by
      apply listSum_le; intro A hA
      have ⟨_, hAl⟩ := mem_allRows_iff.mp hA
      apply listSum_le; intro B hB
      have ⟨_, hBl⟩ := mem_allRows_iff.mp hB
      by_cases hBA : B = A
      · rw [ite_eq_left hBA, ite_eq_left hBA]; omega
      · rw [ite_eq_right hBA, ite_eq_right hBA]
        have heqA : q ^ (r - A.length) * q ^ A.length = q ^ r := by rw [← Int.pow_add, Nat.sub_add_cancel hAl]
        have heqB : q ^ (r - B.length) * q ^ B.length = q ^ r := by rw [← Int.pow_add, Nat.sub_add_cancel hBl]
        exact weighted_cauchy_schwarz
          (int_pow_pos (by omega : 0 < q) (r - A.length))
          (int_pow_pos (by omega : 0 < q) (r - B.length))
          (int_pow_pos (by omega : 0 < q) r)
          heqA heqB (H.R0 m A B) (u A) (u B)
    -- By symmetry `R0 m A B = R0 m B A`, the lower bound simplifies to `-2 * ∑_A u_A^2 * (W_A * ∑_{B ≠ A} w_B |R0 A B|)`!
    have hlow_simp :
        listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          if B = A then 0
          else -((Int.natAbs (H.R0 m A B) : Int) *
            (q ^ (r - B.length) * q ^ A.length * (u A * u A) +
             q ^ (r - A.length) * q ^ B.length * (u B * u B))))) =
        -(listSum (allRows N r) (fun A => 2 * (u A * u A) * (q ^ A.length * listSum (allRows N r) (fun B =>
          if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int))))) := by
      let P1 (A B : List Nat) : Int :=
        if B = A then 0 else (Int.natAbs (H.R0 m A B) : Int) * (q ^ (r - B.length) * q ^ A.length * (u A * u A))
      let P2 (A B : List Nat) : Int :=
        if B = A then 0 else (Int.natAbs (H.R0 m A B) : Int) * (q ^ (r - A.length) * q ^ B.length * (u B * u B))
      have h1 : listSum (allRows N r) (fun A => listSum (allRows N r) (fun B =>
          if B = A then 0
          else -((Int.natAbs (H.R0 m A B) : Int) *
            (q ^ (r - B.length) * q ^ A.length * (u A * u A) +
             q ^ (r - A.length) * q ^ B.length * (u B * u B))))) =
        -(listSum (allRows N r) (fun A => listSum (allRows N r) (P1 A)) +
          listSum (allRows N r) (fun A => listSum (allRows N r) (P2 A))) := by
        rw [← listSum_add, ← listSum_neg]
        apply listSum_congr; intro A _
        rw [← listSum_add, ← listSum_neg]
        apply listSum_congr; intro B _
        dsimp only [P1, P2]
        by_cases hBA : B = A
        · simp [hBA]
        · rw [ite_eq_right hBA, ite_eq_right hBA, ite_eq_right hBA, Int.mul_add]
      have hswap : listSum (allRows N r) (fun A => listSum (allRows N r) (P2 A)) =
          listSum (allRows N r) (fun A => listSum (allRows N r) (P1 A)) := by
        rw [listSum_swap]
        apply listSum_congr; intro B hB
        have ⟨hBv, _⟩ := mem_allRows_iff.mp hB
        apply listSum_congr; intro A hA
        have ⟨hAv, _⟩ := mem_allRows_iff.mp hA
        dsimp only [P1, P2]
        by_cases hAB : A = B
        · subst hAB; simp
        · have hBA : B ≠ A := fun h => hAB h.symm
          rw [ite_eq_right hBA, ite_eq_right hAB, H.R0_symm m hAv.1 hBv.1]
      have hP1 : listSum (allRows N r) (fun A => listSum (allRows N r) (P1 A)) =
          listSum (allRows N r) (fun A => (u A * u A) * (q ^ A.length * listSum (allRows N r) (fun B =>
            if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)))) := by
        apply listSum_congr; intro A _
        rw [← listSum_mul_left, ← listSum_mul_left]
        apply listSum_congr; intro B _
        dsimp only [P1]
        by_cases hBA : B = A
        · simp [hBA]
        · rw [ite_eq_right hBA, ite_eq_right hBA]; ac_rfl
      rw [h1, hswap, hP1, ← listSum_add]
      congr 1; apply listSum_congr; intro A _
      have h2x : ∀ a b : Int, a * b + a * b = 2 * a * b := by
        intro a b; have : (2 : Int) = 1 + 1 := rfl; rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
      exact h2x _ _
    -- Combine diagonal and off-diagonal row by row!
    have hdiag_dom : 0 ≤ listSum (allRows N r) (fun A =>
        2 * (u A * u A) * (q ^ r * H.R0 m A A - q ^ A.length * listSum (allRows N r) (fun B =>
          if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)))) := by
      apply listSum_nonneg; intro A hA
      apply Int.mul_nonneg (by have := sq_nonneg (u A); omega)
      have ⟨hAv, hAl⟩ := mem_allRows_iff.mp hA
      by_cases hA2 : 2 ≤ A.length
      · have hgd := H.row_gershgorin_bound hA hA2; dsimp only [q, m] at *; omega
      · -- `|A| ≤ 1`: ALL off-diagonal entries `R0 m A B = 0`, and `R0 m A A ≥ 0`!
        have hoff0 : listSum (allRows N r) (fun B =>
            if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)) = 0 := by
          apply listSum_eq_zero; intro B hB
          have ⟨hBv, hBl⟩ := mem_allRows_iff.mp hB
          by_cases hBA : B = A
          · rw [ite_eq_left hBA]
          · rw [ite_eq_right hBA]
            have hz : H.R0 m A B = 0 := by
              cases hAc : A with
              | nil =>
                have hBne : B ≠ [] := fun h => hBA (h.trans hAc.symm)
                exact H.R0_empty_ne m hBv.1 hBne hBl
              | cons z rest =>
                cases hrc : rest with
                | nil => exact H.R0_singleton_all m (hAv.2 z (hAc ▸ List.mem_cons_self ..)) hBv hBl
                | cons _ _ => rw [hAc, hrc] at hA2; simp at hA2
            rw [hz]; simp
        have hdiag_nn : 0 ≤ H.R0 m A A := by
          cases hAc : A with
          | nil => rw [H.R0_empty_empty]; have := mParam_ge_5 r Δ2 Δpt; dsimp only [m]; omega
          | cons z rest =>
            cases hrc : rest with
            | nil =>
              have hzN := hAv.2 z (hAc ▸ List.mem_cons_self ..)
              have hval1 : ValidSub N [z] := by rw [← hrc, ← hAc]; exact hAv
              rw [H.R0_singleton_all m hzN hval1 (by simp; have := H.hr; omega)]; decide
            | cons _ _ => rw [hAc, hrc] at hA2; simp at hA2
        rw [hoff0, Int.mul_zero, Int.sub_zero]
        exact Int.mul_nonneg (Int.pow_nonneg (by omega)) hdiag_nn
    have hdiff_eq :
        listSum (allRows N r) (fun A => 2 * q ^ r * (u A * u A * H.R0 m A A)) -
        listSum (allRows N r) (fun A => 2 * (u A * u A) * (q ^ A.length * listSum (allRows N r) (fun B =>
          if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)))) =
        listSum (allRows N r) (fun A =>
          2 * (u A * u A) * (q ^ r * H.R0 m A A - q ^ A.length * listSum (allRows N r) (fun B =>
            if B = A then 0 else q ^ (r - B.length) * (Int.natAbs (H.R0 m A B) : Int)))) := by
      rw [← listSum_sub]; apply listSum_congr; intro A _
      rw [Int.mul_sub]
      have h1 : 2 * q ^ r * (u A * u A * H.R0 m A A) = 2 * (u A * u A) * (q ^ r * H.R0 m A A) := by ac_rfl
      rw [h1]
    rw [hsplit]; omega
  by_cases hS : 0 ≤ S
  · exact hS
  · have hneg := Int.mul_neg_of_pos_of_neg hQpos (by omega : S < 0)
    omega

/-- **MASTER THEOREM (`lasserre_critical_diagonal_all_r`)**:
    For **EVERY** relaxation order `r ≥ 3`, **EVERY** vertex count `N : Nat`, and **EVERY**
    `(r + 1)`-uniform hypergraph `H` with pair-codegree `≤ Δ2` and twin-pair codegree `≤ Δpt`,
    the degree-`2r` critical-diagonal Lasserre relaxation satisfies:
      **`L_r(H) ≥ L_r^+(H) ≥ N / mParam r Δ2 Δpt`**
    with an explicit, nonnegative, zero-`sorry`, purely algebraic integer certificate `muCrit H m`! -/
theorem lasserre_critical_diagonal_all_r :
    let m := mParam r Δ2 Δpt
    let D := (m - 1) * m ^ (2 * r)
    let μ := H.muCrit m
    FeasibleLr N r H.isEdge D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * sumObjLr N μ = (N : Int) * D := by
  intro m D μ
  have hm5 := mParam_ge_5 r Δ2 Δpt
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hDpos : 0 < D := Int.mul_pos (by dsimp only [m]; omega) (int_pow_pos hm_pos (2 * r))
  refine ⟨⟨hDpos, H.muCrit_norm m, fun S _ _ he => H.muCrit_edge_zero m S he, ?_⟩,
          H.muCrit_nonneg (by dsimp only [m]; omega), H.muCrit_sumObj m⟩
  intro v
  have hcb := H.quadLr_eq_centered m v
  let u : List Nat → Int := fun A =>
    listSum (allRows N r) (fun I => if sSubset A I then m ^ (r - I.length) * v I else 0)
  have hM0_decomp :
      listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.M0 m A B)) =
      H.quadQ1 m u +
      listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.R0 m A B)) := by
    rw [H.quadQ1_eq_bilinear m u, ← listSum_add]
    apply listSum_congr; intro A _
    rw [← listSum_add]
    apply listSum_congr; intro B _
    unfold R0; rw [Int.mul_sub]; omega
  have hpos_M0 : 0 ≤ listSum (allRows N r) (fun A => listSum (allRows N r) (fun B => u A * u B * H.M0 m A B)) := by
    rw [hM0_decomp]
    have h1 := H.quadQ1_nonneg m u
    have h2 := H.quadR0_nonneg u
    dsimp only [m] at h1 ⊢; omega
  have hm2r_pos : 0 < m ^ (2 * r) := int_pow_pos hm_pos (2 * r)
  have hprod_nn : 0 ≤ m ^ (2 * r) * quadLr N r μ v := by
    dsimp only [μ]; rw [hcb]
    exact Int.mul_nonneg (by omega) hpos_M0
  by_cases hq : 0 ≤ quadLr N r μ v
  · exact hq
  · have hneg := Int.mul_neg_of_pos_of_neg hm2r_pos (by omega : quadLr N r μ v < 0)
    omega

end BoundedHypergraph

/-! ## Section 7. Concrete Unconditional Instantiations (`Steiner`, `Lines(F_4^n)`, `H_{r+1}(N)`) -/

/-! ### 7.1. Universal `(r + 1)`-Uniform Steiner Hypergraphs (`Δ_2 = 1 ⇒ Δ_pt = 0`) -/

/-- Any `(r + 1)`-uniform linear/Steiner hypergraph (`r ≥ 3`, `Δ_2 ≤ 1`) automatically has
    **zero** twin-pair codegree (`Δ_pt = 0`), instantiating `BoundedHypergraph N r 1 0`. -/
def steinerHypergraph (N r : Nat) (hr : 3 ≤ r) (isEdge : List Nat → Bool)
    (edge_valid : ∀ E, isEdge E = true → ValidSub N E ∧ E.length = r + 1)
    (pair_codeg_one : ∀ x y, x < y → y < N →
      ((subsetsOfSize N (r + 1)).filter (fun E => isEdge E && E.contains x && E.contains y)).length ≤ 1) :
    BoundedHypergraph N r 1 0 where
  hr := hr
  hΔ2 := Nat.le_refl 1
  isEdge := isEdge
  edge_valid := edge_valid
  pair_codeg := pair_codeg_one
  pair_twin_codeg := by
    intro x y hxy hyN
    let L := (subsetsOfSize N r).filter (fun J =>
      !J.contains x && !J.contains y && isEdge (sInsert x J) && isEdge (sInsert y J))
    cases hLc : L with
    | nil => change L.length ≤ 0; rw [hLc]; exact Nat.zero_le 0
    | cons J _ =>
      have hJm : J ∈ L := hLc ▸ List.mem_cons_self ..
      have ⟨hJsub, hJcond⟩ := List.mem_filter.mp hJm
      have ⟨hJv, hJl⟩ := validSub_of_mem_subsetsOfSize hJsub
      have hc1 := (Bool.and_eq_true _ _).mp hJcond
      have hc2 := (Bool.and_eq_true _ _).mp hc1.1
      have hc3 := (Bool.and_eq_true _ _).mp hc2.1
      have hxNotJ : x ∉ J := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc3; simp at hc3
      have hyNotJ : y ∉ J := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc3; simp at hc3
      have hEx := hc2.2
      have hEy := hc1.2
      cases hJc : J with
      | nil => rw [hJc] at hJl; simp at hJl; omega
      | cons a rest =>
        cases hrc : rest with
        | nil => rw [hJc, hrc] at hJl; simp at hJl; omega
        | cons b tail =>
          have hab : a < b := by rw [hJc, hrc] at hJv; exact hJv.1.1
          have hbN : b < N := hJv.2 b (by rw [hJc, hrc]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))
          have haJ : a ∈ J := by rw [hJc]; exact List.mem_cons_self ..
          have hbJ : b ∈ J := by rw [hJc, hrc]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
          let E1 := sInsert x J
          let E2 := sInsert y J
          have hne : E1 ≠ E2 := by
            intro heq
            have hx2 : x ∈ E2 := heq ▸ mem_sInsert.mpr (Or.inl rfl)
            rcases mem_sInsert.mp hx2 with hxy' | hxJ'
            · omega
            · exact hxNotJ hxJ'
          let P := (subsetsOfSize N (r + 1)).filter (fun E => isEdge E && E.contains a && E.contains b)
          have h1P : E1 ∈ P := by
            have ⟨hv, hl⟩ := edge_valid E1 hEx
            rw [List.mem_filter]
            refine ⟨mem_subsetsOfSize_of_valid hv hl, ?_⟩
            dsimp only [E1]; simp [hEx, mem_sInsert.mpr (Or.inr haJ), mem_sInsert.mpr (Or.inr hbJ)]
          have h2P : E2 ∈ P := by
            have ⟨hv, hl⟩ := edge_valid E2 hEy
            rw [List.mem_filter]
            refine ⟨mem_subsetsOfSize_of_valid hv hl, ?_⟩
            dsimp only [E2]; simp [hEy, mem_sInsert.mpr (Or.inr haJ), mem_sInsert.mpr (Or.inr hbJ)]
          have hnd : ([E1, E2] : List (List Nat)).Nodup := by
            simp [List.nodup_cons, hne]
          have h2le : 2 ≤ P.length :=
            length_le_of_nodup_subset hnd (fun E hE => by
              cases List.mem_cons.mp hE with
              | inl h => exact h ▸ h1P
              | inr hm => exact (List.mem_singleton.mp hm) ▸ h2P)
          have hP1 : P.length ≤ 1 := pair_codeg_one a b hab hbN
          omega

/-- **Unconditional Steiner Critical-Diagonal Lasserre Barrier (`∀ r ≥ 3, ∀ N`)**:
    Every `(r + 1)`-uniform Steiner hypergraph (`Δ_2 ≤ 1`) satisfies `L_r^+(E) ≥ N / mParam r 1 0`. -/
theorem lasserre_steiner_critical_diagonal_all_r (N r : Nat) (hr : 3 ≤ r)
    (isEdge : List Nat → Bool)
    (edge_valid : ∀ E, isEdge E = true → ValidSub N E ∧ E.length = r + 1)
    (pair_codeg_one : ∀ x y, x < y → y < N →
      ((subsetsOfSize N (r + 1)).filter (fun E => isEdge E && E.contains x && E.contains y)).length ≤ 1) :
    let H := steinerHypergraph N r hr isEdge edge_valid pair_codeg_one
    let m := BoundedHypergraph.mParam r 1 0
    let D := (m - 1) * m ^ (2 * r)
    let μ := H.muCrit m
    FeasibleLr N r isEdge D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * sumObjLr N μ = (N : Int) * D :=
  (steinerHypergraph N r hr isEdge edge_valid pair_codeg_one).lasserre_critical_diagonal_all_r

/-! ### 7.2. Affine Lines in `F_4^n` (`Lines(F_4^n)`, ALL `n ≥ 1`, `r = 3`, Explicit `AG(2, 4)`) -/

/-- Single-digit `F_4 = {0, 1, 2, 3}` arithmetic (`+ = XOR`, `ω = 2`, `ω^2 = 3`). -/
def f4Add1 (a b : Nat) : Nat := Nat.xor (a % 4) (b % 4)
def f4MulW1 (a : Nat) : Nat := match a % 4 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
def f4MulW21 (a : Nat) : Nat := match a % 4 with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
def f4Third1 (a b : Nat) : Nat := f4Add1 a (f4MulW1 (f4Add1 a b))
def f4Fourth1 (a b : Nat) : Nat := f4Add1 a (f4MulW21 (f4Add1 a b))

/-- Digitwise `n`-coordinate third and fourth points on the unique affine line through `x, y ∈ F_4^n`. -/
def f4Third : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y => f4Third1 (x % 4) (y % 4) + 4 * f4Third k (x / 4) (y / 4)

def f4Fourth : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y => f4Fourth1 (x % 4) (y % 4) + 4 * f4Fourth k (x / 4) (y / 4)

/-- Indexed point `t ∈ {0, 1, 2, 3}` on the `F_4^n` line through `(x, y)`. -/
def f4Point (n x y : Nat) (t : Fin 4) : Nat :=
  match t.1 with
  | 0 => x
  | 1 => y
  | 2 => f4Third n x y
  | _ => f4Fourth n x y

def f4Point1 (a b : Nat) (t : Fin 4) : Nat :=
  match t.1 with
  | 0 => a % 4
  | 1 => b % 4
  | 2 => f4Third1 a b
  | _ => f4Fourth1 a b

def f4ThirdFin (i j : Fin 4) : Fin 4 := ⟨f4Third1 i.1 j.1 % 4, Nat.mod_lt _ (by decide)⟩
def f4FourthFin (i j : Fin 4) : Fin 4 := ⟨f4Fourth1 i.1 j.1 % 4, Nat.mod_lt _ (by decide)⟩

theorem f4Third1_lt4 (a b : Nat) : f4Third1 a b < 4 := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have h : ∀ x y : Fin 4, f4Third1 x.1 y.1 < 4 := by decide
  have h1 := h ⟨a % 4, ha⟩ ⟨b % 4, hb⟩
  simpa [f4Third1, f4Add1, f4MulW1, Nat.mod_mod] using h1

theorem f4Fourth1_lt4 (a b : Nat) : f4Fourth1 a b < 4 := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have h : ∀ x y : Fin 4, f4Fourth1 x.1 y.1 < 4 := by decide
  have h1 := h ⟨a % 4, ha⟩ ⟨b % 4, hb⟩
  simpa [f4Fourth1, f4Add1, f4MulW21, Nat.mod_mod] using h1

theorem f4Third_lt : ∀ (n x y : Nat), f4Third n x y < 4 ^ n
  | 0, _, _ => by simp [f4Third]
  | k + 1, x, y => by
    unfold f4Third
    have h1 := f4Third1_lt4 (x % 4) (y % 4)
    have h2 := f4Third_lt k (x / 4) (y / 4)
    rw [Nat.pow_succ]; omega

theorem f4Fourth_lt : ∀ (n x y : Nat), f4Fourth n x y < 4 ^ n
  | 0, _, _ => by simp [f4Fourth]
  | k + 1, x, y => by
    unfold f4Fourth
    have h1 := f4Fourth1_lt4 (x % 4) (y % 4)
    have h2 := f4Fourth_lt k (x / 4) (y / 4)
    rw [Nat.pow_succ]; omega

theorem f4Point_mod4 (k x y : Nat) (t : Fin 4) :
    f4Point (k + 1) x y t % 4 = f4Point1 (x % 4) (y % 4) t := by
  rcases t with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [f4Point, f4Point1]
  | 1, _ => simp [f4Point, f4Point1]
  | 2, _ =>
    simp only [f4Point, f4Point1, f4Third]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f4Third1_lt4 _ _)]
  | 3, _ =>
    simp only [f4Point, f4Point1, f4Fourth]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f4Fourth1_lt4 _ _)]

theorem f4Point_div4 (k x y : Nat) (t : Fin 4) :
    f4Point (k + 1) x y t / 4 = f4Point k (x / 4) (y / 4) t := by
  rcases t with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ =>
    simp only [f4Point, f4Third]
    have h1 := f4Third1_lt4 (x % 4) (y % 4)
    omega
  | 3, _ =>
    simp only [f4Point, f4Fourth]
    have h1 := f4Fourth1_lt4 (x % 4) (y % 4)
    omega

theorem f4_digit_affine_third : ∀ a b i j : Fin 4,
    f4Third1 (f4Point1 a.1 b.1 i) (f4Point1 a.1 b.1 j) = f4Point1 a.1 b.1 (f4ThirdFin i j) := by
  decide

theorem f4_digit_affine_fourth : ∀ a b i j : Fin 4,
    f4Fourth1 (f4Point1 a.1 b.1 i) (f4Point1 a.1 b.1 j) = f4Point1 a.1 b.1 (f4FourthFin i j) := by
  decide

theorem f4Third_affine : ∀ (n x y : Nat) (i j : Fin 4), x < 4 ^ n → y < 4 ^ n →
    f4Third n (f4Point n x y i) (f4Point n x y j) = f4Point n x y (f4ThirdFin i j)
  | 0, x, y, i, j, hx, hy => by
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    rcases f4ThirdFin i j with ⟨v, hv⟩
    match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | k + 1, x, y, i, j, hx, hy => by
    have hxd : x / 4 < 4 ^ k := by rw [Nat.pow_succ] at hx; omega
    have hyd : y / 4 < 4 ^ k := by rw [Nat.pow_succ] at hy; omega
    unfold f4Third
    rw [f4Point_mod4, f4Point_mod4, f4Point_div4, f4Point_div4,
        f4Third_affine k (x / 4) (y / 4) i j hxd hyd]
    have hdig : f4Third1 (f4Point1 (x % 4) (y % 4) i) (f4Point1 (x % 4) (y % 4) j) =
        f4Point1 (x % 4) (y % 4) (f4ThirdFin i j) :=
      f4_digit_affine_third ⟨x % 4, Nat.mod_lt x (by decide)⟩ ⟨y % 4, Nat.mod_lt y (by decide)⟩ i j
    rw [hdig]
    have hmod := f4Point_mod4 k x y (f4ThirdFin i j)
    have hdiv := f4Point_div4 k x y (f4ThirdFin i j)
    omega

theorem f4Fourth_affine : ∀ (n x y : Nat) (i j : Fin 4), x < 4 ^ n → y < 4 ^ n →
    f4Fourth n (f4Point n x y i) (f4Point n x y j) = f4Point n x y (f4FourthFin i j)
  | 0, x, y, i, j, hx, hy => by
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    rcases f4FourthFin i j with ⟨v, hv⟩
    match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | k + 1, x, y, i, j, hx, hy => by
    have hxd : x / 4 < 4 ^ k := by rw [Nat.pow_succ] at hx; omega
    have hyd : y / 4 < 4 ^ k := by rw [Nat.pow_succ] at hy; omega
    unfold f4Fourth
    rw [f4Point_mod4, f4Point_mod4, f4Point_div4, f4Point_div4,
        f4Fourth_affine k (x / 4) (y / 4) i j hxd hyd]
    have hdig : f4Fourth1 (f4Point1 (x % 4) (y % 4) i) (f4Point1 (x % 4) (y % 4) j) =
        f4Point1 (x % 4) (y % 4) (f4FourthFin i j) :=
      f4_digit_affine_fourth ⟨x % 4, Nat.mod_lt x (by decide)⟩ ⟨y % 4, Nat.mod_lt y (by decide)⟩ i j
    rw [hdig]
    have hmod := f4Point_mod4 k x y (f4FourthFin i j)
    have hdiv := f4Point_div4 k x y (f4FourthFin i j)
    omega

/-- Strictly sorted canonical 4-point affine line through `x, y ∈ F_4^n`. -/
def f4Line (n x y : Nat) : List Nat :=
  sInsert x (sInsert y (sInsert (f4Third n x y) [f4Fourth n x y]))

theorem f4_fin_cover : ∀ i j t : Fin 4, i ≠ j →
    t = i ∨ t = j ∨ t = f4ThirdFin i j ∨ t = f4FourthFin i j := by
  decide

theorem f4Line_eq_of_two_points {n x y : Nat} (hx : x < 4 ^ n) (hy : y < 4 ^ n)
    {i j : Fin 4} (hij : i ≠ j) :
    f4Line n (f4Point n x y i) (f4Point n x y j) = f4Line n x y := by
  have hs1 : IsStrict (f4Line n (f4Point n x y i) (f4Point n x y j)) :=
    isStrict_sInsert (isStrict_sInsert (isStrict_sInsert (isStrict_singleton _)))
  have hs2 : IsStrict (f4Line n x y) :=
    isStrict_sInsert (isStrict_sInsert (isStrict_sInsert (isStrict_singleton _)))
  apply isStrict_ext hs1 hs2; intro z
  unfold f4Line
  rw [f4Third_affine n x y i j hx hy, f4Fourth_affine n x y i j hx hy]
  simp only [mem_sInsert, List.mem_singleton]
  have hp : ∀ t : Fin 4, f4Point n x y t = x ∨ f4Point n x y t = y ∨
      f4Point n x y t = f4Third n x y ∨ f4Point n x y t = f4Fourth n x y := by
    intro ⟨v, hv⟩; match v, hv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact hp i
    · exact hp j
    · exact hp (f4ThirdFin i j)
    · exact hp (f4FourthFin i j)
  · intro h
    have hcov : ∃ t : Fin 4, z = f4Point n x y t := by
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
    rcases hcov with ⟨t, rfl⟩
    rcases f4_fin_cover i j t hij with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Exact affine line predicate on `F_4^n` (`4`-uniform Steiner hypergraph on `[0, 4^n)`). -/
def isLineF4 (n : Nat) (E : List Nat) : Bool :=
  match E with
  | [a, b, c, d] => decide (a < b ∧ b < c ∧ c < d ∧ d < 4 ^ n) && (E == f4Line n a b)
  | _ => false

theorem linesF4_edge_valid (n : Nat) (E : List Nat) (hE : isLineF4 n E = true) :
    ValidSub (4 ^ n) E ∧ E.length = 4 := by
  unfold isLineF4 at hE
  match E with
  | [a, b, c, d] =>
    have hc := (Bool.and_eq_true _ _).mp hE
    have hlt := of_decide_eq_true hc.1
    refine ⟨⟨⟨hlt.1, hlt.2.1, hlt.2.2.1, trivial⟩, fun x hx => ?_⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  | [] => cases hE
  | [_] => cases hE
  | [_, _] => cases hE
  | [_, _, _] => cases hE
  | _ :: _ :: _ :: _ :: _ :: _ => cases hE

theorem linesF4_pair_codeg_one (n : Nat) (u v : Nat) (huv : u < v) (_hv : v < 4 ^ n) :
    ((subsetsOfSize (4 ^ n) 4).filter (fun E => isLineF4 n E && E.contains u && E.contains v)).length ≤ 1 := by
  let P := (subsetsOfSize (4 ^ n) 4).filter (fun E => isLineF4 n E && E.contains u && E.contains v)
  have hsub : ∀ E ∈ P, E ∈ [f4Line n u v] := by
    intro E hE
    rw [List.mem_singleton]
    have ⟨_, hcond⟩ := List.mem_filter.mp hE
    have hc1 := (Bool.and_eq_true _ _).mp hcond
    have hc2 := (Bool.and_eq_true _ _).mp hc1.1
    have huE : u ∈ E := List.contains_iff_mem.mp hc2.2
    have hvE : v ∈ E := List.contains_iff_mem.mp hc1.2
    have hEe := hc2.1
    unfold isLineF4 at hEe
    match E with
    | [a, b, c, d] =>
      have ha := (Bool.and_eq_true _ _).mp hEe
      have hlt := of_decide_eq_true ha.1
      have hEeq : [a, b, c, d] = f4Line n a b := eq_of_beq ha.2
      have haN : a < 4 ^ n := by omega
      have hbN : b < 4 ^ n := by omega
      have hmem_pt : ∀ w ∈ f4Line n a b, ∃ t : Fin 4, w = f4Point n a b t := by
        intro w hw
        unfold f4Line at hw
        simp only [mem_sInsert, List.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
        · exact ⟨⟨3, by decide⟩, rfl⟩
      rcases hmem_pt u (hEeq ▸ huE) with ⟨i, hi⟩
      rcases hmem_pt v (hEeq ▸ hvE) with ⟨j, hj⟩
      have hij : i ≠ j := fun he => by subst he; rw [← hi] at hj; omega
      have huniq := f4Line_eq_of_two_points haN hbN hij
      rw [← hi, ← hj] at huniq
      exact hEeq.trans huniq.symm
    | [] => cases hEe
    | [_] => cases hEe
    | [_, _] => cases hEe
    | [_, _, _] => cases hEe
    | _ :: _ :: _ :: _ :: _ :: _ => cases hEe
  exact length_le_of_nodup_subset ((nodup_subsetsOfSize (4 ^ n) 4).filter _) hsub

/-- `Lines(F_4^n)` instantiated as a Steiner `BoundedHypergraph (4^n) 3 1 0` for EVERY `n : Nat`. -/
def linesF4Hypergraph (n : Nat) : BoundedHypergraph (4 ^ n) 3 1 0 :=
  steinerHypergraph (4 ^ n) 3 (Nat.le_refl 3) (isLineF4 n)
    (linesF4_edge_valid n) (linesF4_pair_codeg_one n)

/-- **Unconditional Degree-6 Lasserre Barrier on `Lines(F_4^n)` for ALL Dimensions `n : Nat`**
    (including explicit `AG(2, 4)` at `n = 2`):
      `L_3(Lines(F_4^n)) ≥ L_3^+(Lines(F_4^n)) ≥ 4^n / mParam 3 1 0`. -/
theorem lasserre_linesF4_all_n (n : Nat) :
    let H := linesF4Hypergraph n
    let m := BoundedHypergraph.mParam 3 1 0
    let D := (m - 1) * m ^ 6
    let μ := H.muCrit m
    FeasibleLr (4 ^ n) 3 (isLineF4 n) D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * sumObjLr (4 ^ n) μ = ((4 ^ n : Nat) : Int) * D :=
  (linesF4Hypergraph n).lasserre_critical_diagonal_all_r

/-- Concrete non-vacuity sanity check: `AG(2, 4) = Lines(F_4^2)` has literally `20` affine lines on `16` points. -/
theorem ag24_line_count_exact :
    ((subsetsOfSize 16 4).filter (isLineF4 2)).length = 20 := by
  decide

/-! ### 7.3. Arithmetic Progression Hypergraph `H_{r+1}(N)` (`∀ r ≥ 3, ∀ N : Nat`) -/

/-- Exact arithmetic progression list `[a, a + d, ..., a + (k - 1) * d]`. -/
def apList (a d : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => a :: apList (a + d) d k

theorem length_apList (a d : Nat) : ∀ k : Nat, (apList a d k).length = k
  | 0 => rfl
  | k + 1 => by simp [apList, length_apList (a + d) d k]

theorem mem_apList_iff {a d x : Nat} :
    ∀ {k : Nat}, x ∈ apList a d k ↔ ∃ i, i < k ∧ x = a + i * d
  | 0 => by simp [apList]
  | k + 1 => by
    simp only [apList, List.mem_cons, mem_apList_iff]
    constructor
    · intro h
      rcases h with rfl | ⟨i, hik, rfl⟩
      · exact ⟨0, Nat.zero_lt_succ k, by simp⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hik, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · intro ⟨i, hik, hxe⟩
      cases i with
      | zero => left; simpa using hxe
      | succ j =>
        right
        exact ⟨j, Nat.lt_of_succ_lt_succ hik, by rw [Nat.add_mul, Nat.one_mul] at hxe; omega⟩

theorem isStrict_apList {a d : Nat} (hd : 0 < d) : ∀ k : Nat, IsStrict (apList a d k)
  | 0 => isStrict_nil
  | k + 1 => by
    rw [apList, isStrict_cons_iff]
    refine ⟨fun x hx => ?_, isStrict_apList hd k⟩
    rcases mem_apList_iff.mp hx with ⟨i, _, rfl⟩
    omega

/-- Exact `(r + 1)`-AP hyperedge predicate on `[0, N)`. -/
def isAPEdge (N r : Nat) (E : List Nat) : Bool :=
  match E with
  | a :: b :: _ => decide (a < b ∧ a + r * (b - a) < N) && (E == apList a (b - a) (r + 1))
  | _ => false

theorem apEdge_elim {N r : Nat} {E : List Nat} (hE : isAPEdge N r E = true) :
    ∃ a d, 0 < d ∧ a + r * d < N ∧ E = apList a d (r + 1) := by
  unfold isAPEdge at hE
  match E with
  | a :: b :: t =>
    have hc := (Bool.and_eq_true _ _).mp hE
    have hlt := of_decide_eq_true hc.1
    exact ⟨a, b - a, by omega, hlt.2, eq_of_beq hc.2⟩
  | [] => cases hE
  | [_] => cases hE

theorem ap_edge_valid (N r : Nat) (E : List Nat) (hE : isAPEdge N r E = true) :
    ValidSub N E ∧ E.length = r + 1 := by
  rcases apEdge_elim hE with ⟨a, d, hd, hlt, rfl⟩
  refine ⟨⟨isStrict_apList hd (r + 1), fun x hx => ?_⟩, length_apList a d (r + 1)⟩
  rcases mem_apList_iff.mp hx with ⟨i, hik, rfl⟩
  have hle : i * d ≤ r * d := Nat.mul_le_mul_right d (by omega)
  omega

theorem ap_pair_codeg_le (N r : Nat) (x y : Nat) (hxy : x < y) (_hy : y < N) :
    ((subsetsOfSize N (r + 1)).filter (fun E => isAPEdge N r E && E.contains x && E.contains y)).length ≤
    (r + 1) * (r + 1) := by
  let cands : List (List Nat) :=
    (List.range (r + 1)).flatMap (fun i => (List.range (r + 1)).map (fun j =>
      let d := (y - x) / (j - i)
      apList (x - i * d) d (r + 1)))
  have hclen : cands.length ≤ (r + 1) * (r + 1) := by
    have h1 := length_flatMap_le (List.range (r + 1))
      (fun i => (List.range (r + 1)).map (fun j =>
        let d := (y - x) / (j - i)
        apList (x - i * d) d (r + 1))) (r + 1)
      (fun _ _ => by simp)
    rw [List.length_range] at h1; exact h1
  have hsub : ∀ E ∈ (subsetsOfSize N (r + 1)).filter (fun E => isAPEdge N r E && E.contains x && E.contains y),
      E ∈ cands := by
    intro E hE
    have ⟨_, hcond⟩ := List.mem_filter.mp hE
    have hc1 := (Bool.and_eq_true _ _).mp hcond
    have hc2 := (Bool.and_eq_true _ _).mp hc1.1
    rcases apEdge_elim hc2.1 with ⟨a, d, hd, _, rfl⟩
    have hxE := mem_apList_iff.mp (List.contains_iff_mem.mp hc2.2)
    have hyE := mem_apList_iff.mp (List.contains_iff_mem.mp hc1.2)
    rcases hxE with ⟨i, hi, hxe⟩
    rcases hyE with ⟨j, hj, hye⟩
    have hij : i < j := by
      by_cases h : i < j
      · exact h
      · have hle : j * d ≤ i * d := Nat.mul_le_mul_right d (by omega)
        omega
    have hdiff : (j - i) * d = y - x := by
      rw [Nat.sub_mul]; have hle : i * d ≤ j * d := Nat.mul_le_mul_right d (by omega); omega
    have hd_eq : (y - x) / (j - i) = d := by
      rw [← hdiff, Nat.mul_div_cancel_left d (by omega)]
    have ha_eq : x - i * d = a := by omega
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
    dsimp only; rw [hd_eq, ha_eq]
  exact Nat.le_trans (length_le_of_nodup_subset ((nodup_subsetsOfSize N (r + 1)).filter _) hsub) hclen

/-- Exact step recovery when removing ONE element from an `(r + 1)`-AP (`r ≥ 3`):
    `min (j1 - j0) (j2 - j1) = d` identically! -/
theorem ap_remove_one_step {a d z j0 j1 j2 : Nat} {tail : List Nat} {r : Nat}
    (hd : 0 < d) (hJs : IsStrict (j0 :: j1 :: j2 :: tail)) (_hzNotJ : z ∉ j0 :: j1 :: j2 :: tail)
    (heq : sInsert z (j0 :: j1 :: j2 :: tail) = apList a d (r + 1)) :
    Nat.min (j1 - j0) (j2 - j1) = d := by
  have hj0 : j0 ∈ apList a d (r + 1) := heq ▸ mem_sInsert.mpr (Or.inr (List.mem_cons_self ..))
  have hj1 : j1 ∈ apList a d (r + 1) := heq ▸ mem_sInsert.mpr (Or.inr (List.mem_cons_of_mem j0 (List.mem_cons_self ..)))
  have hj2 : j2 ∈ apList a d (r + 1) := heq ▸ mem_sInsert.mpr (Or.inr (List.mem_cons_of_mem j0 (List.mem_cons_of_mem j1 (List.mem_cons_self ..))))
  rcases mem_apList_iff.mp hj0 with ⟨i0, hi0, h0e⟩
  rcases mem_apList_iff.mp hj1 with ⟨i1, hi1, h1e⟩
  rcases mem_apList_iff.mp hj2 with ⟨i2, hi2, h2e⟩
  have hlt01 : j0 < j1 := hJs.1
  have hlt12 : j1 < j2 := hJs.2.1
  have hi01 : i0 < i1 := by
    by_cases h : i0 < i1; · exact h
    · have := Nat.mul_le_mul_right d (show i1 ≤ i0 by omega); omega
  have hi12 : i1 < i2 := by
    by_cases h : i1 < i2; · exact h
    · have := Nat.mul_le_mul_right d (show i2 ≤ i1 by omega); omega
  -- Helper: any `w ∈ j0 :: j1 :: j2 :: tail` with `j0 < w ∧ w < j2` MUST equal `j1`!
  have hbetween : ∀ w ∈ j0 :: j1 :: j2 :: tail, j0 < w → w < j2 → w = j1 := by
    intro w hw h1 h2
    cases List.mem_cons.mp hw with
    | inl h => omega
    | inr hw1 =>
      cases List.mem_cons.mp hw1 with
      | inl h => exact h
      | inr hw2 =>
        cases List.mem_cons.mp hw2 with
        | inl h => omega
        | inr hwt => have := isStrict_head_lt (isStrict_tail (isStrict_tail hJs)) w hwt; omega
  -- For any index `t` with `i0 < t < i2` and `t ≠ i1`, `a + t * d` MUST equal `z`!
  have hmust_z : ∀ t, i0 < t → t < i2 → t ≠ i1 → a + t * d = z := by
    intro t h1 h2 hne
    have hmem : a + t * d ∈ sInsert z (j0 :: j1 :: j2 :: tail) :=
      heq.symm ▸ mem_apList_iff.mpr ⟨t, by omega, rfl⟩
    rcases mem_sInsert.mp hmem with htz | htJ
    · exact htz
    · have hgt : j0 < a + t * d := by
        have := Nat.mul_lt_mul_of_pos_right h1 hd; omega
      have hlt : a + t * d < j2 := by
        have := Nat.mul_lt_mul_of_pos_right h2 hd; omega
      have htj1 := hbetween (a + t * d) htJ hgt hlt
      have htd : t * d = i1 * d := by omega
      exact False.elim (hne (Nat.eq_of_mul_eq_mul_right hd htd))
  -- Therefore AT MOST ONE of `i1 - i0 ≥ 2` and `i2 - i1 ≥ 2` can hold!
  have hone : i1 = i0 + 1 ∨ i2 = i1 + 1 := by
    by_cases h1 : i1 = i0 + 1
    · exact Or.inl h1
    · by_cases h2 : i2 = i1 + 1
      · exact Or.inr h2
      · have hz1 := hmust_z (i0 + 1) (by omega) (by omega) (by omega)
        have hz2 := hmust_z (i1 + 1) (by omega) (by omega) (by omega)
        have hlt := Nat.mul_lt_mul_of_pos_right (show i0 + 1 < i1 + 1 by omega) hd
        omega
  have hd01 : j1 - j0 = (i1 - i0) * d := by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (show i0 ≤ i1 by omega); omega
  have hd12 : j2 - j1 = (i2 - i1) * d := by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right d (show i1 ≤ i2 by omega); omega
  have hge01 : d ≤ j1 - j0 := by
    rw [hd01]; have := Nat.mul_le_mul_right d (show 1 ≤ i1 - i0 by omega); simpa using this
  have hge12 : d ≤ j2 - j1 := by
    rw [hd12]; have := Nat.mul_le_mul_right d (show 1 ≤ i2 - i1 by omega); simpa using this
  cases hone with
  | inl h1 =>
    have he1 : j1 - j0 = d := by rw [hd01, show i1 - i0 = 1 by omega, Nat.one_mul]
    rw [he1]; exact Nat.min_eq_left hge12
  | inr h2 =>
    have he2 : j2 - j1 = d := by rw [hd12, show i2 - i1 = 1 by omega, Nat.one_mul]
    rw [he2]; exact Nat.min_eq_right hge01

theorem ap_pair_twin_codeg_le_one (N r : Nat) (hr : 3 ≤ r) (x y : Nat) (hxy : x < y) (_hy : y < N) :
    ((subsetsOfSize N r).filter (fun J =>
      !J.contains x && !J.contains y && isAPEdge N r (sInsert x J) && isAPEdge N r (sInsert y J))).length ≤ 1 := by
  let d0 := (y - x) / (r + 1)
  let Juniq := apList (x + d0) d0 r
  let P := (subsetsOfSize N r).filter (fun J =>
    !J.contains x && !J.contains y && isAPEdge N r (sInsert x J) && isAPEdge N r (sInsert y J))
  have hsub : ∀ J ∈ P, J ∈ [Juniq] := by
    intro J hJ
    rw [List.mem_singleton]
    have ⟨hJsub, hcond⟩ := List.mem_filter.mp hJ
    have ⟨hJv, hJl⟩ := validSub_of_mem_subsetsOfSize hJsub
    have hc1 := (Bool.and_eq_true _ _).mp hcond
    have hc2 := (Bool.and_eq_true _ _).mp hc1.1
    have hc3 := (Bool.and_eq_true _ _).mp hc2.1
    have hxNotJ : x ∉ J := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc3; simp at hc3
    have hyNotJ : y ∉ J := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc3; simp at hc3
    rcases apEdge_elim hc2.2 with ⟨a1, d1, hd1, _, hE1⟩
    rcases apEdge_elim hc1.2 with ⟨a2, d2, hd2, _, hE2⟩
    -- Step 1: Recover `d1 = d2` via `ap_remove_one_step` on the first 3 elements of `J`!
    have hd_eq : d1 = d2 := by
      cases hJc : J with
      | nil => rw [hJc] at hJl; simp at hJl; omega
      | cons j0 r1 =>
        cases hrc1 : r1 with
        | nil => rw [hJc, hrc1] at hJl; simp at hJl; omega
        | cons j1 r2 =>
          cases hrc2 : r2 with
          | nil => rw [hJc, hrc1, hrc2] at hJl; simp at hJl; omega
          | cons j2 tail =>
            have hJeq : J = j0 :: j1 :: j2 :: tail := by rw [hJc, hrc1, hrc2]
            have hJs : IsStrict (j0 :: j1 :: j2 :: tail) := hJeq ▸ hJv.1
            have hxN : x ∉ j0 :: j1 :: j2 :: tail := hJeq ▸ hxNotJ
            have hyN : y ∉ j0 :: j1 :: j2 :: tail := hJeq ▸ hyNotJ
            have h1 := ap_remove_one_step hd1 hJs hxN (hJeq ▸ hE1)
            have h2 := ap_remove_one_step hd2 hJs hyN (hJeq ▸ hE2)
            omega
    subst hd_eq
    -- Step 2: Locate `x` in `E1` and `y` in `E2`: neither can be interior (`0 < ix < r` forces `a1 = a2 ⇒ x = y`)!
    rcases mem_apList_iff.mp (hE1 ▸ mem_sInsert.mpr (Or.inl rfl)) with ⟨ix, hix, hxe⟩
    rcases mem_apList_iff.mp (hE2 ▸ mem_sInsert.mpr (Or.inl rfl)) with ⟨iy, hiy, hye⟩
    have hnot_eq_a : a1 ≠ a2 := by
      intro heq; subst heq
      have hx2 : x ∈ sInsert y J := hE2.symm ▸ hE1 ▸ mem_sInsert.mpr (Or.inl rfl)
      rcases mem_sInsert.mp hx2 with hxy' | hxJ'
      · omega
      · exact hxNotJ hxJ'
    -- Any `w ∈ E1` with `w ≠ x` lies in `J ⊆ E2`, hence `a2 ≤ w ≤ a2 + r * d1`!
    have hE1_in_E2 : ∀ i, i < r + 1 → i ≠ ix → a2 ≤ a1 + i * d1 ∧ a1 + i * d1 ≤ a2 + r * d1 := by
      intro i hik hne
      have hm1 : a1 + i * d1 ∈ sInsert x J := hE1.symm ▸ mem_apList_iff.mpr ⟨i, hik, rfl⟩
      have hne_x : a1 + i * d1 ≠ x := fun h => hne (Nat.eq_of_mul_eq_mul_right hd1 (by omega))
      have hmJ : a1 + i * d1 ∈ J := (mem_sInsert.mp hm1).resolve_left hne_x
      have hm2 : a1 + i * d1 ∈ apList a2 d1 (r + 1) := hE2 ▸ mem_sInsert.mpr (Or.inr hmJ)
      rcases mem_apList_iff.mp hm2 with ⟨j, hj, hje⟩
      have hle : j * d1 ≤ r * d1 := Nat.mul_le_mul_right d1 (by omega)
      omega
    have hE2_in_E1 : ∀ j, j < r + 1 → j ≠ iy → a1 ≤ a2 + j * d1 ∧ a2 + j * d1 ≤ a1 + r * d1 := by
      intro j hjk hne
      have hm2 : a2 + j * d1 ∈ sInsert y J := hE2.symm ▸ mem_apList_iff.mpr ⟨j, hjk, rfl⟩
      have hne_y : a2 + j * d1 ≠ y := fun h => hne (Nat.eq_of_mul_eq_mul_right hd1 (by omega))
      have hmJ : a2 + j * d1 ∈ J := (mem_sInsert.mp hm2).resolve_left hne_y
      have hm1 : a2 + j * d1 ∈ apList a1 d1 (r + 1) := hE1 ▸ mem_sInsert.mpr (Or.inr hmJ)
      rcases mem_apList_iff.mp hm1 with ⟨i, hi, hie⟩
      have hle : i * d1 ≤ r * d1 := Nat.mul_le_mul_right d1 (by omega)
      omega
    have hix_end : ix = 0 ∨ ix = r := by
      by_cases h0 : ix = 0
      · exact Or.inl h0
      · by_cases hr' : ix = r
        · exact Or.inr hr'
        · have hb0 := hE1_in_E2 0 (by omega) (by omega)
          have hbr := hE1_in_E2 r (by omega) (by omega)
          simp at hb0
          exact False.elim (hnot_eq_a (by omega))
    have hiy_end : iy = 0 ∨ iy = r := by
      by_cases h0 : iy = 0
      · exact Or.inl h0
      · by_cases hr' : iy = r
        · exact Or.inr hr'
        · have hb0 := hE2_in_E1 0 (by omega) (by omega)
          have hbr := hE2_in_E1 r (by omega) (by omega)
          simp at hb0
          exact False.elim (hnot_eq_a (by omega))
    -- Step 3: `x < y` forces `ix = 0 ∧ iy = r` and `a2 = a1 + d1`!
    have hb1 := hE1_in_E2 1 (by omega)
    have hb2 := hE2_in_E1 1 (by omega)
    have hix0 : ix = 0 := by
      cases hix_end with
      | inl h => exact h
      | inr h =>
        -- If `ix = r`, `x = a1 + r * d1`; check `iy = 0` or `iy = r`:
        cases hiy_end with
        | inl hy0 =>
          have h0 := hE1_in_E2 0 (by omega) (by omega)
          have h1 := hE2_in_E1 r (by omega) (by omega)
          rw [h] at hxe; rw [hy0] at hye
          simp at h0 hye; omega
        | inr hyr =>
          have h0 := hE1_in_E2 0 (by omega) (by omega)
          have h1 := hE2_in_E1 0 (by omega) (by omega)
          simp at h0 h1; exact False.elim (hnot_eq_a (by omega))
    have hiyr : iy = r := by
      cases hiy_end with
      | inr h => exact h
      | inl hy0 =>
        have h0 := hE1_in_E2 r (by omega) (by omega)
        have h1 := hE2_in_E1 r (by omega) (by omega)
        exact False.elim (hnot_eq_a (by omega))
    -- Now `ix = 0` (`x = a1`) and `iy = r` (`y = a2 + r * d1`), and `a1 + d1 ∈ J ⊆ E2`, `a2 ∈ J ⊆ E1`:
    have ha2_eq : a2 = a1 + d1 := by
      have h1 := hE1_in_E2 1 (by omega) (by omega)
      have h2 := hE2_in_E1 0 (by omega) (by omega)
      have hmJ : a2 ∈ J := by
        have hm0 : a2 ∈ apList a2 d1 (r + 1) := mem_apList_iff.mpr ⟨0, by omega, by simp⟩
        have hm : a2 ∈ sInsert y J := hE2.symm ▸ hm0
        have hpos : 0 < r * d1 := Nat.mul_pos (by omega) hd1
        have hye' : y = a2 + r * d1 := hiyr ▸ hye
        exact (mem_sInsert.mp hm).resolve_left (by omega)
      have hm1 : a2 ∈ apList a1 d1 (r + 1) := hE1 ▸ mem_sInsert.mpr (Or.inr hmJ)
      rcases mem_apList_iff.mp hm1 with ⟨k, _, hke⟩
      have hkpos : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hke; exact False.elim (hnot_eq_a hke.symm)
        · omega
      have hk1 : k = 1 := by
        by_cases hk2 : 2 ≤ k
        · have := Nat.mul_le_mul_right d1 hk2; omega
        · omega
      subst hk1; simpa using hke
    have hx_eq : x = a1 := by subst hix0; simpa using hxe
    have hy_eq : y = a1 + (r + 1) * d1 := by
      subst hiyr; rw [ha2_eq] at hye
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hd1_eq_d0 : d1 = d0 := by
      dsimp only [d0]
      have hsub_yx : y - x = (r + 1) * d1 := by omega
      rw [hsub_yx, Nat.mul_div_cancel_left d1 (by omega)]
    -- Finally, `J = apList (a1 + d1) d1 r = Juniq`!
    apply isStrict_ext hJv.1 (isStrict_apList (hd1_eq_d0 ▸ hd1) r)
    intro w
    rw [mem_apList_iff, ← hd1_eq_d0, hx_eq]
    constructor
    · intro hwJ
      have hw1 : w ∈ apList a1 d1 (r + 1) := hE1 ▸ mem_sInsert.mpr (Or.inr hwJ)
      rcases mem_apList_iff.mp hw1 with ⟨k, hkr, rfl⟩
      have hkpos : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hwJ; exact False.elim (hxNotJ (hx_eq ▸ hwJ))
        · omega
      exact ⟨k - 1, by omega, by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.mul_le_mul_right d1 hkpos; omega⟩
    · intro ⟨i, hir, hwe⟩
      subst hwe
      have hm1 : a1 + d1 + i * d1 ∈ sInsert x J :=
        hE1.symm ▸ mem_apList_iff.mpr ⟨i + 1, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
      exact (mem_sInsert.mp hm1).resolve_left (by omega)
  exact length_le_of_nodup_subset ((nodup_subsetsOfSize N r).filter _) hsub

/-- `(r + 1)`-AP hypergraph `H_{r+1}(N)` instantiated as `BoundedHypergraph N r ((r + 1)^2) 1`
    for **EVERY `r ≥ 3`** and **EVERY `N : Nat`**! -/
def apHypergraph (N r : Nat) (hr : 3 ≤ r) : BoundedHypergraph N r ((r + 1) * (r + 1)) 1 where
  hr := hr
  hΔ2 := Nat.mul_le_mul (show 1 ≤ r + 1 by omega) (show 1 ≤ r + 1 by omega)
  isEdge := isAPEdge N r
  edge_valid := ap_edge_valid N r
  pair_codeg := ap_pair_codeg_le N r
  pair_twin_codeg := ap_pair_twin_codeg_le_one N r hr

/-- **CROWN JEWEL COROLLARY (`lasserre_Hkp1_critical_diagonal_all_r`)**:
    For **EVERY** relaxation order `r ≥ 3` (`k = r + 1 ≥ 4`, covering Degree-6 `L_3^+(H_4(N))`,
    **Degree-8 `L_4^+(H_5(N))`**, **Degree-10 `L_5^+(H_6(N))`**, and ALL higher orders simultaneously!)
    and **EVERY `N : Nat`**, the critical-diagonal Lasserre relaxation satisfies:
      **`L_r(H_{r+1}(N)) ≥ L_r^+(H_{r+1}(N)) ≥ N / mParam r ((r + 1)^2) 1`**
    with an explicit, nonnegative, zero-`sorry`, zero-import integer certificate! -/
theorem lasserre_Hkp1_critical_diagonal_all_r (N r : Nat) (hr : 3 ≤ r) :
    let H := apHypergraph N r hr
    let m := BoundedHypergraph.mParam r ((r + 1) * (r + 1)) 1
    let D := (m - 1) * m ^ (2 * r)
    let μ := H.muCrit m
    FeasibleLr N r (isAPEdge N r) D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * sumObjLr N μ = (N : Int) * D :=
  (apHypergraph N r hr).lasserre_critical_diagonal_all_r

/-- Concrete Degree-8 (`r = 4`, `k = 5`) instantiation on `H_5(N)` for ALL `N : Nat`! -/
theorem lasserre_degree8_H5_all_N (N : Nat) :
    let H := apHypergraph N 4 (by decide)
    let m := BoundedHypergraph.mParam 4 25 1
    let D := (m - 1) * m ^ 8
    let μ := H.muCrit m
    FeasibleLr N 4 (isAPEdge N 4) D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * sumObjLr N μ = (N : Int) * D :=
  lasserre_Hkp1_critical_diagonal_all_r N 4 (by decide)

/-- Non-vacuity check: `H_4(7)` has literally `5` four-term APs and `H_5(9)` has literally `6` five-term APs. -/
theorem ap_edge_counts_H4_7_H5_9 :
    ((subsetsOfSize 7 4).filter (isAPEdge 7 3)).length = 5 ∧
    ((subsetsOfSize 9 5).filter (isAPEdge 9 4)).length = 6 := by
  decide

end LasserreCriticalDiagonalAllR
