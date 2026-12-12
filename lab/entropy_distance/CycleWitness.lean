/- SPDX-License-Identifier: Apache-2.0
   An induced 3-AP counterexample to substituting the vertex deletion number
   for the number of packed overlapping pairs in the upper entropy bound.
   Lean 4.35.0. All evaluations are kernel reductions. -/
import Std

namespace E1.CycleWitness

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Vertices, in increasing order, in the zero-based interval of length 19. -/
def U : List Nat := [0,1,2,3,7,9,11,18]

/-- Increasing triples a,b,c with b-a = c-b > 0. -/
def progressions (V : List Nat) : List (List Nat) :=
  V.flatMap fun a => V.flatMap fun b =>
    if a < b ∧ b + b - a ∈ V then [[a,b,b+b-a]] else []

theorem progression_iff (V : List Nat) (a b c : Nat) :
    [a,b,c] ∈ progressions V ↔ a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ a < b ∧ a + c = b + b := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i hxy
      simp only [List.mem_singleton, List.cons.injEq] at h
      obtain ⟨rfl,rfl,rfl,_⟩ := h
      exact ⟨hx,hy,hxy.2,hxy.1,by omega⟩
    · simp at h
  · rintro ⟨ha,hb,hc,hab,he⟩
    have eq : b+b-a = c := by omega
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
    simp [eq,hab,hc]

def E : List (List Nat) :=
  [[0,1,2],[0,9,18],[1,2,3],[3,7,11],[7,9,11]]

theorem all_edges : progressions U = E := by decide

/-- Every subset is represented by its increasing list of vertices. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: xs => subsets xs ++ (subsets xs).map (a :: ·)

theorem subsets_complete {V X : List Nat} (h : X.Sublist V) : X ∈ subsets V := by
  induction h with
  | slnil => simp [subsets]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem subsets_sound {V X : List Nat} (h : X ∈ subsets V) : X.Sublist V := by
  induction V generalizing X with
  | nil => simp [subsets] at h; subst X; exact .slnil
  | cons a xs ih =>
    rcases List.mem_append.mp h with h | h
    · exact .cons a (ih h)
    · obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp h
      exact .cons_cons a (ih hys)

theorem subsets_unique {V : List Nat} (h : V.Nodup) : (subsets V).Nodup := by
  induction V with
  | nil => simp [subsets]
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp h
    have hu := ih hxs
    rw [subsets, List.nodup_append]
    refine ⟨hu, hu.map (fun x => a :: x) (fun _ _ h he => h (List.cons.inj he).2), ?_⟩
    intro ys hy ws hm heq
    subst ws
    obtain ⟨zs,_,rfl⟩ := List.mem_map.mp hm
    exact ha ((subsets_sound hy).subset (List.mem_cons_self ..))

theorem subsets_length (V : List Nat) : (subsets V).length = 2^V.length := by
  induction V with
  | nil => simp [subsets]
  | cons a xs ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]

/-- An independent selection contains no full edge. -/
def independent (F : List (List Nat)) (X : List Nat) : Bool :=
  F.all fun e => !(e.all (· ∈ X))

/-- A vertex deletion removes exactly those edges meeting the deleted vertices. -/
def residual (F : List (List Nat)) (X : List Nat) : List (List Nat) :=
  F.filter fun e => e.all (· ∉ X)

def matching (F : List (List Nat)) : Bool :=
  F.all fun e => F.all fun f => e == f || e.all (· ∉ f)

def I (V : List Nat) : Nat :=
  ((subsets V).filter (independent (progressions V))).length

def Minimum (V : List Nat) (P : List Nat → Bool) (n : Nat) : Prop :=
  (∃ X, X.Sublist V ∧ P X = true ∧ X.length = n) ∧
    ∀ X, X.Sublist V → P X = true → n ≤ X.length

theorem count : I U = 152 := by
  unfold I
  rw [all_edges]
  decide

theorem cover_minimum :
    Minimum U (fun X => (residual (progressions U) X).isEmpty) 3 := by
  rw [all_edges]
  refine ⟨⟨[0,1,7], ?_, by decide, rfl⟩, ?_⟩
  · exact subsets_sound (by decide)
  · have cert : (subsets U).all (fun X => decide (3 ≤ X.length) ||
        !(residual E X).isEmpty) = true := by decide
    intro X hx he
    have h := List.all_eq_true.mp cert X (subsets_complete hx)
    simpa [he] using h

theorem deletion_minimum :
    Minimum U (fun X => matching (residual (progressions U) X)) 2 := by
  rw [all_edges]
  refine ⟨⟨[0,3], ?_, by decide, rfl⟩, ?_⟩
  · exact subsets_sound (by decide)
  · have cert : (subsets U).all (fun X => decide (2 ≤ X.length) ||
        !matching (residual E X)) = true := by decide
    intro X hx he
    have h := List.all_eq_true.mp cert X (subsets_complete hx)
    simpa [he] using h

/-- Denominator-cleared strict reverse of the proposed upper bound.
    I(U)/2^8 = 19/32 = 532/896 > (7/8)^3 (46/49)^2 = 529/896. -/
theorem counterexample :
    U.Nodup ∧ (subsets U).Nodup ∧ U.length = 8 ∧ progressions U = E ∧
    I U = 152 ∧
    Minimum U (fun X => (residual (progressions U) X).isEmpty) 3 ∧
    Minimum U (fun X => matching (residual (progressions U) X)) 2 ∧
    2^U.length * 7^3 * 46^2 < I U * 8^3 * 49^2 :=
  ⟨by decide, subsets_unique (by decide), rfl, all_edges, count, cover_minimum,
    deletion_minimum, by rw [count]; decide⟩

#print axioms progression_iff
#print axioms subsets_complete
#print axioms subsets_sound
#print axioms subsets_unique
#print axioms subsets_length
#print axioms counterexample

end E1.CycleWitness
