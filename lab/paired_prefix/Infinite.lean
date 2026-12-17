import Cuts
set_option autoImplicit false
namespace Burst
open Uniform

abbrev State := Nat × List Nat

open Classical in
noncomputable def nextState (P : Nat → Prop) (q : State) : State :=
  if P q.1 then (11*q.1, step q.1 q.2)
  else (3*q.1, joinBlock q.2 (extremal q.1) q.1)

noncomputable def walk (P : Nat → Prop) (b : Nat) : Nat → State
  | 0 => (b, extremal b)
  | j+1 => nextState P (walk P b j)

def valid (q : State) : Prop := 0 < q.1 ∧ Good q.2 q.1 ∧ Rich q.1 q.2.length 0

theorem forget {m s e : Nat} (h : Rich m s e) : Rich m s 0 := by
  intro x hx
  have := h x hx
  omega

theorem initial (b : Nat) (hb : 0 < b) : valid (b,extremal b) := by
  refine ⟨hb,(extremal_spec b).1,?_⟩
  change Rich b (extremal b).length 0
  rw [(extremal_spec b).2]
  intro x hx
  have := mono hx
  have := mono (show b-x ≤ b by omega)
  omega

variable {P : Nat → Prop} {b : Nat}
def Safe (P : Nat → Prop) := ∀ m, P m → 100*D m ≤ r m

theorem preserved (ok : Safe P) {q : State} (v : valid q) : valid (nextState P q) := by
  rcases q with ⟨m,S⟩
  change 0 < m ∧ Good S m ∧ Rich m S.length 0 at v
  unfold nextState
  simp only
  split
  · next h =>
      exact ⟨by change 0 < 11*m; omega,stepGood v.2.1,forget (reserve v.2.2 (ok m h))⟩
  · refine ⟨by change 0 < 3*m; omega,glue v.2.1 (extremal_spec m).1,?_⟩
    simp only [joinBlock,List.length_append,List.length_map,(extremal_spec m).2]
    exact forget (pureRich v.2.2)

theorem chain (ok : Safe P) (hb : 0 < b) (i : Nat) : valid (walk P b i) := by
  induction i with
  | zero => exact initial b hb
  | succ i ih => exact preserved ok ih

theorem factor (P : Nat → Prop) (b i : Nat) :
    3*(walk P b i).1 ≤ (walk P b (i+1)).1 ∧ (walk P b (i+1)).1 ≤ 11*(walk P b i).1 := by
  rw [walk,nextState]
  split <;> simp only <;> omega

theorem nested {i j : Nat} (h : i ≤ j) : (walk P b i).2 ⊆ (walk P b j).2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact fun _ h => h
  | succ d ih =>
    intro x hx
    rw [Nat.add_succ,walk,nextState]
    split <;> exact List.mem_append.mpr (.inl (ih hx))

def union (P : Nat → Prop) (b x : Nat) : Prop := ∃ j, x ∈ (walk P b j).2

theorem freeUnion (ok : Safe P) (hb : 0 < b) :
    ∀ x y z, union P b x → union P b y → union P b z → x < y → y < z → x+z ≠ 2*y := by
  rintro x y z ⟨i,hx⟩ ⟨j,hy⟩ ⟨k,hz⟩
  exact (chain ok hb (i+j+k)).2.1.2.2 x (nested (by omega : i ≤ i+j+k) hx)
    y (nested (by omega : j ≤ i+j+k) hy) z (nested (by omega : k ≤ i+j+k) hz)

theorem far (ok : Safe P) (hb : 0 < b) (i : Nat) : i < (walk P b i).1 := by
  induction i with
  | zero => exact (chain ok hb 0).1
  | succ i ih =>
    have := factor P b i
    omega

theorem infiniteUnion (ok : Safe P) (hb : 0 < b) : ∀ K, ∃ x, K ≤ x ∧ union P b x := by
  intro K
  let m := (walk P b K).1
  have l : K < m := far ok hb K
  have v := chain ok hb K
  have inc : (walk P b K).2.length < (walk P b (K+1)).2.length := by
    rw [walk,nextState]
    have pos : 0 < r (walk P b K).1 := r_pos _ v.1
    split
    · next h =>
        have t := size (walk P b K).1 (walk P b K).2
        have := ok _ h
        simp only
        omega
    · simp only [joinBlock,List.length_append,List.length_map,(extremal_spec _).2]
      omega
  obtain ⟨x,hx⟩ : ∃ x, x ∈ (walk P b (K+1)).2 ∧ x ∉ (walk P b K).2 := by
    apply Classical.byContradiction
    intro h
    have sub : (walk P b (K+1)).2 ⊆ (walk P b K).2 := by
      intro x hx
      exact Classical.byContradiction (fun z => h ⟨x,hx,z⟩)
    have := (chain ok hb (K+1)).2.1.1.length_le_of_subset sub
    omega
  refine ⟨x,?_,K+1,hx.1⟩
  have a := hx.1
  rw [walk,nextState] at a
  change K < (walk P b K).1 at l
  split at a <;> rcases List.mem_append.mp a with old | fresh
  · exact False.elim (hx.2 old)
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp fresh
    omega
  · exact False.elim (hx.2 old)
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp fresh
    omega

theorem crossing (ok : Safe P) (hb : 0 < b) {i n : Nat}
    (lo : (walk P b i).1 ≤ n) (hi : n ≤ (walk P b (i+1)).1)
    {e : Nat} (h : Rich (walk P b i).1 (walk P b i).2.length e) :
    (P (walk P b i).1 ∧ r n+e ≤ 4*count (union P b) n + 4*D (walk P b i).1) ∨
    (¬P (walk P b i).1 ∧ r n+e ≤ 4*count (union P b) n) := by
  have sub : ∀ x ∈ (walk P b (i+1)).2, union P b x := fun _ hx => ⟨i+1,hx⟩
  have g := (chain ok hb i).2.1
  rw [walk,nextState] at hi sub
  split at hi
  · next a =>
      rw [ite_eq_left a] at sub
      exact Or.inl ⟨a,cuts g h lo hi sub⟩
  · next a =>
      rw [ite_eq_right a] at sub
      have t := first (d:=0) g (extremal_spec _).1 h (by rw [(extremal_spec _).2]; omega) lo hi sub
      exact Or.inr ⟨a,by omega⟩

theorem afterBurst (ok : Safe P) (hb : 0 < b) (i n : Nat)
    (p : P (walk P b i).1) (lo : (walk P b (i+1)).1 ≤ n)
    (hi : n ≤ (walk P b (i+2)).1) (large : 100 ≤ r (walk P b (i+1)).1) :
    203*r n ≤ 800*count (union P b) n := by
  have h : Rich (walk P b (i+1)).1 (walk P b (i+1)).2.length (r (walk P b (i+1)).1/4) := by
    rw [walk,nextState,ite_eq_left p]
    exact reserve (chain ok hb i).2.2 (ok _ p)
  have top := mono (Nat.le_trans hi (factor P b (i+1)).2)
  have := mul_le 11 (walk P b (i+1)).1
  rcases crossing ok hb lo hi h with ⟨a,t⟩ | ⟨_,t⟩
  · have u := ok _ a
    omega
  · omega

#print axioms freeUnion
#print axioms infiniteUnion
#print axioms crossing
#print axioms afterBurst
end Burst
