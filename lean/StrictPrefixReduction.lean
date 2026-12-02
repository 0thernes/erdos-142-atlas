import CutoffDensity
import IntervalMaximum

/-!
# General Strict-Prefix Reduction (P1 Lemma 5.2 and Theorem 5.4)

Zero-Mathlib Lean 4.35.0 formalization of P1 Lemma 5.2 for arbitrary progression length `k`,
difference cutoff `D`, rational target `p / q`, and ceiling `M`, together with the resulting
all-length finite certificate inequality (Theorem 5.4) and limiting-density upper bound.
No `sorry`, no `native_decide`, no custom axioms.
-/

namespace StrictPrefixReduction

open CutoffDensity
open Erdos142Patched

/-- Signed score `σ(w) = q · ones(w) - p · |w|` for target ratio `p / q`. -/
def score (p q : Nat) (w : List Bool) : Int :=
  (q : Int) * (w.count true : Int) - (p : Int) * (w.length : Int)

theorem score_nil (p q : Nat) : score p q [] = 0 := by
  simp [score]

theorem score_append (p q : Nat) (u v : List Bool) :
    score p q (u ++ v) = score p q u + score p q v := by
  simp only [score, List.count_append, List.length_append, Int.natCast_add, Int.mul_add]
  omega

/-- Every suffix of a `(k, D)`-admissible word is `(k, D)`-admissible. -/
theorem admissible_suffix {k D : Nat} {u v : List Bool}
    (h : Admissible k D (u ++ v)) : Admissible k D v := by
  intro start d hd hD hall
  apply h (u.length + start) d hd hD
  intro j
  have hget : (u ++ v)[u.length + start + j.val * d]? = v[start + j.val * d]? := by
    have hidx : u.length + start + j.val * d = u.length + (start + j.val * d) := by omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right u.length _)]
    simp
  rw [hget]
  exact hall j

/-- Every nonempty prefix of `w` has strictly positive score. -/
def StrictPrefix (p q : Nat) (w : List Bool) : Prop :=
  ∀ u v : List Bool, w = u ++ v → u ≠ [] → 0 < score p q u

/-- Constructive prefix scanner: returns `none` if every nonempty prefix of length `≤ m`
    has strictly positive score, or `some i` (`1 ≤ i ≤ m`) with `score p q (w.take i) ≤ 0`. -/
def findNonposPrefix (p q : Nat) (w : List Bool) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
    match findNonposPrefix p q w m with
    | some i => some i
    | none => if decide (0 < score p q (w.take (m + 1))) then none else some (m + 1)

private theorem findNonposPrefix_none {p q : Nat} {w : List Bool} :
    ∀ m, findNonposPrefix p q w m = none → ∀ i, 1 ≤ i → i ≤ m → 0 < score p q (w.take i) := by
  intro m h i hi1 him
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [findNonposPrefix] at h
    cases hrec : findNonposPrefix p q w m with
    | some j =>
      rw [hrec] at h
      cases h
    | none =>
      rw [hrec] at h
      by_cases hpos : 0 < score p q (w.take (m + 1))
      · by_cases heq : i = m + 1
        · subst heq; exact hpos
        · exact ih hrec (by omega)
      · simp [hpos] at h

private theorem findNonposPrefix_some {p q : Nat} {w : List Bool} :
    ∀ m i, findNonposPrefix p q w m = some i →
      1 ≤ i ∧ i ≤ m ∧ score p q (w.take i) ≤ 0 := by
  intro m i h
  induction m with
  | zero => cases h
  | succ m ih =>
    simp only [findNonposPrefix] at h
    cases hrec : findNonposPrefix p q w m with
    | some j =>
      rw [hrec] at h
      injection h with hji
      subst hji
      have ⟨h1, h2, h3⟩ := ih hrec
      exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
    | none =>
      rw [hrec] at h
      by_cases hpos : 0 < score p q (w.take (m + 1))
      · simp [hpos] at h
      · simp [hpos] at h
        subst h
        exact ⟨by omega, Nat.le_refl _, by omega⟩

private theorem split_prefix_case (p q : Nat) (w : List Bool) :
    StrictPrefix p q w ∨ ∃ u v : List Bool, w = u ++ v ∧ u ≠ [] ∧ score p q u ≤ 0 := by
  cases h : findNonposPrefix p q w w.length with
  | none =>
    left
    intro u v huv hne
    have hlen : u.length ≤ w.length := by rw [huv, List.length_append]; omega
    have hpos : 1 ≤ u.length := by
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have htake : w.take u.length = u := by
      rw [huv, List.take_left]
    rw [← htake]
    exact findNonposPrefix_none w.length h u.length hpos hlen
  | some i =>
    right
    have ⟨h1, h2, hscore⟩ := findNonposPrefix_some w.length i h
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, ?_, hscore⟩
    intro hnil
    have hlen : (w.take i).length = 0 := by rw [hnil]; rfl
    rw [List.length_take] at hlen
    omega

/-- **P1 Lemma 5.2 (general strict-prefix reduction).**
    For arbitrary `k`, `D`, `p`, `q`, and ceiling `M`, if every `(k, D)`-admissible word
    in the strict-prefix class satisfies `σ(w) ≤ M`, then every `(k, D)`-admissible word
    satisfies `σ(w) ≤ M`. Purely constructive (zero `Classical.choice`). -/
theorem strict_prefix_reduction {k D p q : Nat} {M : Int}
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ M) :
    ∀ w : List Bool, Admissible k D w → score p q w ≤ M := by
  intro w
  suffices hlen : ∀ n (w : List Bool), w.length ≤ n → Admissible k D w → score p q w ≤ M by
    exact hlen w.length w (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hle hadm
    cases w with
    | nil =>
      apply hP [] hadm
      intro u v huv hne
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => cases huv
    | cons _ _ => simp at hle
  | succ n ih =>
    intro w hle hadm
    cases split_prefix_case p q w with
    | inl hsp => exact hP w hadm hsp
    | inr hex =>
      obtain ⟨u, v, huv, hne, hu⟩ := hex
      have hulen : 1 ≤ u.length := by
        cases u with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hvlen : v.length ≤ n := by
        have : w.length = u.length + v.length := by rw [huv, List.length_append]
        omega
      have hvadm : Admissible k D v := admissible_suffix (huv ▸ hadm)
      have hv := ih v hvlen hvadm
      rw [huv, score_append]
      omega

/-- Natural-number affine form of Lemma 5.2: `q · ones(w) ≤ p · |w| + M` for every admissible word. -/
theorem affine_bound_of_strict_prefix {k D p q M : Nat}
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ (M : Int)) :
    ∀ w : List Bool, Admissible k D w → q * w.count true ≤ p * w.length + M := by
  intro w hadm
  have h := strict_prefix_reduction hP w hadm
  simp only [score] at h
  omega

/-- Helper: indicator Boolean word of a `Nodup` subset `S ⊆ [0, n)`. -/
def indicatorWord (S : List Nat) (n : Nat) : List Bool :=
  (List.range n).map (fun x => decide (x ∈ S))

theorem indicatorWord_length (S : List Nat) (n : Nat) :
    (indicatorWord S n).length = n := by
  simp [indicatorWord]

private theorem count_true_map_decide (l : List Nat) (S : List Nat) :
    (l.map (fun x => decide (x ∈ S))).count true = (l.filter (fun x => decide (x ∈ S))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ S
    · simp [ha, ih]
    · simp [ha, ih]

private theorem filter_range_length_eq {S : List Nat} {n : Nat}
    (hnodup : S.Nodup) (hbound : ∀ x ∈ S, x < n) :
    ((List.range n).filter (fun x => decide (x ∈ S))).length = S.length := by
  have hnd : ((List.range n).filter (fun x => decide (x ∈ S))).Nodup :=
    List.Sublist.nodup List.filter_sublist List.nodup_range
  have hle1 : ((List.range n).filter (fun x => decide (x ∈ S))).length ≤ S.length := by
    apply hnd.length_le_of_subset
    intro x hx
    have hmem := List.mem_filter.mp hx
    exact of_decide_eq_true hmem.2
  have hle2 : S.length ≤ ((List.range n).filter (fun x => decide (x ∈ S))).length := by
    apply hnodup.length_le_of_subset
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hbound x hx), decide_eq_true hx⟩
  exact Nat.le_antisymm hle1 hle2

theorem indicatorWord_count {S : List Nat} {n : Nat}
    (hnodup : S.Nodup) (hbound : ∀ x ∈ S, x < n) :
    (indicatorWord S n).count true = S.length := by
  unfold indicatorWord
  rw [count_true_map_decide]
  exact filter_range_length_eq hnodup hbound

theorem indicatorWord_admissible {k D n : Nat} {S : List Nat}
    (hfree : APFreeList k S) : Admissible k D (indicatorWord S n) := by
  intro start d hd _ hall
  apply hfree start d hd
  intro i hi
  have hj := hall ⟨i, hi⟩
  simp only [indicatorWord] at hj
  by_cases hlt : start + i * d < n
  · rw [List.getElem?_eq_getElem (by simp [hlt])] at hj
    simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hj
    exact of_decide_eq_true hj
  · rw [List.getElem?_eq_none (by simp; omega)] at hj
    cases hj

/-- **P1 Theorem 5.4 (general finite certificate inequality).**
    Any strict-prefix certificate `(p, q, M)` at any cutoff `D` implies
    `q · r_k(n) ≤ p · n + M` for every interval length `n` (and `k ≥ 1`). -/
theorem r_bound_of_strict_prefix {k D p q M : Nat} (hk : 1 ≤ k)
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ (M : Int))
    (n : Nat) :
    q * r k n ≤ p * n + M := by
  obtain ⟨S, hS, hcard⟩ := interval_r_attained hk n
  have hadm : Admissible k D (indicatorWord S n) := indicatorWord_admissible hS.2.2
  have haff := affine_bound_of_strict_prefix hP (indicatorWord S n) hadm
  rw [indicatorWord_count hS.1 hS.2.1, indicatorWord_length, hcard] at haff
  exact haff

/-- Floor form of P1 Theorem 5.4 for `q > 0`: `r_k(n) ≤ (p * n + M) / q`. -/
theorem r_le_div_of_strict_prefix {k D p q M : Nat} (hk : 1 ≤ k) (hq : 0 < q)
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ (M : Int))
    (n : Nat) :
    r k n ≤ (p * n + M) / q := by
  have h := r_bound_of_strict_prefix hk hP n
  rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
  exact h

/-- Limiting-density upper bound from Lemma 5.2: if `β_k(D) = a / b`, then `a / b ≤ p / q`. -/
theorem density_le_of_strict_prefix {k D a b p q M : Nat}
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ (M : Int))
    (hdens : IsDensity k D a b) :
    a * q ≤ p * b := by
  have haff := affine_bound_of_strict_prefix hP
  by_cases hle : a * q ≤ p * b
  · exact hle
  · exfalso
    have hgt : p * b + 1 ≤ a * q := by omega
    let t := 2 * q * b + 1
    obtain ⟨N, hN⟩ := hdens.2 t (by dsimp [t]; omega)
    let n := max N (t * M + 1)
    have hnN : N ≤ n := Nat.le_max_left _ _
    have hnM : t * M + 1 ≤ n := Nat.le_max_right _ _
    obtain ⟨w, hlen, hadm, hlow⟩ := (hN n hnN).2
    have hup := haff w hadm
    rw [hlen] at hup
    have hlow_q := Nat.mul_le_mul_left q hlow
    have hup_tb := Nat.mul_le_mul_left (t * b) hup
    have hcomb : t * (a * q) * n ≤ t * (p * b) * n + t * b * M + q * b * n := by
      have e1 : q * (t * (a * n)) = t * (a * q) * n := by ac_rfl
      have e2 : q * (t * (b * w.count true) + b * n) =
          t * b * (q * w.count true) + q * b * n := by
        rw [Nat.mul_add]; congr 1 <;> ac_rfl
      have e3 : t * b * (p * n + M) = t * (p * b) * n + t * b * M := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      rw [e1, e2] at hlow_q
      rw [e3] at hup_tb
      omega
    have hbm : t * b * M ≤ b * n := by
      have : t * M ≤ n := by omega
      have h1 := Nat.mul_le_mul_left b this
      have e : b * (t * M) = t * b * M := by ac_rfl
      rw [e] at h1
      exact h1
    have hstrict : t * (p * b) * n + t * n ≤ t * (a * q) * n := by
      have h1 := Nat.mul_le_mul_right n (Nat.mul_le_mul_left t hgt)
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at h1
      exact h1
    have hbpos : 1 ≤ b := hdens.1
    have hqb : b * n + q * b * n < t * n := by
      have hcoef : b + q * b < t := by
        dsimp [t]
        have : 1 ≤ b := hbpos
        have : q * b ≤ q * b := Nat.le_refl _
        by_cases hq0 : q = 0
        · subst hq0
          -- If q = 0 then a * 0 ≤ p * b already held, contradicting hle.
          exact absurd (Nat.zero_le _) hle
        · have hle_qb : b ≤ q * b := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hq0)
          have h2 : 2 * q * b = q * b + q * b := by rw [Nat.two_mul, Nat.add_mul]
          omega
      have hn0 : 0 < n := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hcoef hn0
      rw [Nat.add_mul] at hmul
      exact hmul
    omega

/-- Non-vacuity witness: `StrictPrefix 1 2 [true]` holds with score `1`. -/
theorem nonvacuity_strict_prefix : StrictPrefix 1 2 [true] ∧ score 1 2 [true] = 1 := by
  constructor
  · intro u v huv hne
    cases u with
    | nil => exact absurd rfl hne
    | cons a us =>
      cases us with
      | nil =>
        cases huv
        decide
      | cons _ _ => cases huv
  · decide

end StrictPrefixReduction
