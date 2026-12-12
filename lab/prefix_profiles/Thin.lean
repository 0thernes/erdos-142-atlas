import Peak

set_option autoImplicit false

namespace Peak

open Uniform (r)

private theorem parts_length (T : List Nat) (p : Nat → Bool) :
    (T.filter p).length + (T.filter (fun x => !p x)).length = T.length := by
  induction T with
  | nil => rfl
  | cons x T ih => cases h : p x <;> simp [h] <;> omega

/-- Keep the given prefix and then as many new points as needed, up to availability. -/
theorem thin (T : List Nat) (N M m : Nat) (hT : Good T N) :
    ∃ U, Good U N ∧ (∀ x, x < M → (x ∈ U ↔ x ∈ T)) ∧
      min m T.length ≤ U.length ∧ U.length ≤ max m M := by
  let p := fun x : Nat => decide (x < M)
  let A := T.filter p
  let B := T.filter (fun x => !p x)
  let C := B.take (m - A.length)
  have ha (x : Nat) : x ∈ A ↔ x ∈ T ∧ x < M := by simp [A, p]
  have hc (x : Nat) (h : x ∈ C) : x ∈ T ∧ M ≤ x := by
    have hb : x ∈ B := (List.take_sublist (m - A.length) B).subset h
    simpa [B, p] using hb
  have ad : A.Nodup := hT.1.sublist (List.filter_sublist ..)
  have bd : B.Nodup := hT.1.sublist List.filter_sublist
  have cd : C.Nodup := bd.sublist (List.take_sublist (m - A.length) B)
  have incl : A ++ C ⊆ T := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ((ha x).mp h).1
    · exact (hc x h).1
  refine ⟨A ++ C, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    refine ⟨ad, cd, ?_⟩
    intro x hx y hy
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ((ha x).mp hx).2 (hc y hy).2)
  · exact fun x hx => hT.2.1 x (incl hx)
  · exact fun x hx y hy z hz => hT.2.2 x (incl hx) y (incl hy) z (incl hz)
  · intro x hx
    exact ⟨fun h => incl h, fun h => List.mem_append.mpr (Or.inl ((ha x).mpr ⟨h, hx⟩))⟩
  · have sub : A ⊆ List.range M :=
      fun x hx => List.mem_range.mpr ((ha x).mp hx).2
    have le : A.length ≤ M := by simpa using ad.length_le_of_subset sub
    have parts : A.length + B.length = T.length := parts_length T p
    rw [List.length_append, show C.length = min (m - A.length) B.length from List.length_take]
    omega

/-- Every desired integer count is approximable to a prescribed relative tolerance. -/
theorem targeted (hs : Sparse) (S : List Nat) (M a : Nat) (hS : Good S M) :
    ∃ n₀, ∀ N ≥ n₀, ∀ m ≤ r N, ∃ U, Good U N ∧ (∀ x, x < M → (x ∈ U ↔ x ∈ S)) ∧
        a * m ≤ a * U.length + r N ∧ a * U.length ≤ a * m + r N := by
  obtain ⟨n₀, ext⟩ := extend hs S M a hS
  refine ⟨n₀ + 3^(a*M), ?_⟩
  intro N hN m hm
  have g := grows (a*M) N (by omega)
  obtain ⟨T, hT, e, hi⟩ := ext N (Nat.le_trans (Nat.le_add_right _ _) hN)
  obtain ⟨U, hU, s, lo, up⟩ := thin T N M m hT
  refine ⟨U, hU, fun x hx => (s x hx).trans (e x hx), ?_, ?_⟩
  · by_cases h : m ≤ U.length
    · exact Nat.le_trans (Nat.mul_le_mul_left a h) (Nat.le_add_right _ _)
    · have := Nat.mul_le_mul_left a (show T.length ≤ U.length by omega)
      have := Nat.mul_le_mul_left a hm
      omega
  · by_cases h : U.length ≤ m
    · exact Nat.le_trans (Nat.mul_le_mul_left a h) (Nat.le_add_right _ _)
    · have := Nat.mul_le_mul_left a (show U.length ≤ M by omega)
      omega

#print axioms targeted

end Peak
