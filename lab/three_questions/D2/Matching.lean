/-
Finite matching estimates, with vertices represented by distinct natural numbers.
Edges may list a vertex more than once, e.g. when a cyclic progression wraps.
-/
import Std
set_option autoImplicit false
namespace Antipodes

abbrev Family := List Nat → Prop

def Clear (E : Family) (A : List Nat) : Prop := ∀ e, E e → e ⊆ A → False

def dropEdge (A e : List Nat) := A.filter (fun x => !(decide (x ∈ e)))

inductive Pack (E : Family) : Nat → List Nat → Prop
| zero (A) : Pack E 0 A
| cons {e A n} : E e → e ⊆ A → Pack E n (dropEdge A e) → Pack E (n+1) A

variable {E Base : Family} {k n M T R : Nat} {A e : List Nat}

private theorem splitLength (A e : List Nat) :
    A.length = (A.filter (fun x => decide (x ∈ e))).length + (dropEdge A e).length := by
  unfold dropEdge
  induction A with
  | nil => simp
  | cons a t ih =>
    by_cases h : a ∈ e
    · simp [h]; omega
    · simp [h]; omega

theorem removal (ha : A.Nodup) :
    A.length ≤ (dropEdge A e).length + e.length := by
  have h : (A.filter (fun x => decide (x ∈ e))) ⊆ e := by
    intro x mem
    simpa using (List.mem_filter.mp mem).2
  have nle := (ha.sublist List.filter_sublist).length_le_of_subset h
  have eq := splitLength A e
  omega

theorem clean (rank : ∀ e, E e → e.length ≤ k) (ha : A.Nodup)
    (hp : ¬Pack E (n+1) A) :
    ∃ B, B.Sublist A ∧ Clear E B ∧ A.length ≤ B.length + k*n := by
  induction n generalizing A with
  | zero =>
    refine ⟨A,.refl _,?_,by simp⟩
    intro e he hs
    exact hp (.cons he hs (.zero _))
  | succ n ih =>
    by_cases h : Clear E A
    · exact ⟨A,.refl _,h,by omega⟩
    · have witness : ∃ e, E e ∧ e ⊆ A := by
        apply Classical.byContradiction
        exact fun h0 => h (fun e he hs => h0 ⟨e,he,hs⟩)
      obtain ⟨e,he,hs⟩ := witness
      have sub : (dropEdge A e).Sublist A := List.filter_sublist
      obtain ⟨B,s,c,b⟩ := ih (ha.sublist sub) (fun w => hp (.cons he hs w))
      refine ⟨B,s.trans sub,c,?_⟩
      have r := removal (e:=e) ha
      have he' := rank e he
      rw [Nat.mul_succ]
      omega

/-- Extremal values for the base family and its edge-free subfamily. -/
structure Optima (Base E : Family) (M T : Nat) : Prop where
  distinct : ∀ A, Base A → A.Nodup
  hereditary : ∀ A B, Base A → B.Sublist A → Base B
  maxBase : ∀ A, Base A → A.length ≤ M
  maxClear : ∀ A, Base A → Clear E A → A.length ≤ T
  attained : ∃ A, Base A ∧ Clear E A ∧ A.length = T

/-- A matching cap n suffices, since the least cap is the matching number. -/
def LeastCost (Base E : Family) (M R : Nat) : Prop :=
  (∀ A n, Base A → ¬Pack E (n+1) A → R ≤ M - A.length + n) ∧
  (∃ A n, Base A ∧ ¬Pack E (n+1) A ∧ M - A.length + n = R)

theorem bounds (o : Optima Base E M T) (c : LeastCost Base E M R)
    (rank : ∀ e, E e → e.length ≤ k) (hk : 1 ≤ k) :
    R ≤ M - T ∧ M - T ≤ k*R := by
  constructor
  · obtain ⟨A,b,h,t⟩ := o.attained
    have np : ¬ Pack E (0+1) A := by
      intro p
      cases p with
      | cons he hs _ => exact h _ he hs
    simpa [t] using c.1 A 0 b np
  · obtain ⟨A,n,b,p,r⟩ := c.2
    obtain ⟨B,s,h,le⟩ := clean rank (o.distinct _ b) p
    have t := o.maxClear B (o.hereditary _ _ b s) h
    have a := o.maxBase _ b
    have cost := Nat.mul_le_mul_right (M - A.length) hk
    rw [← r,Nat.mul_add]
    omega

#print axioms clean
#print axioms bounds
end Antipodes
