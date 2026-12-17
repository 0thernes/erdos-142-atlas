import Burst
set_option autoImplicit false
namespace Burst
open Uniform

theorem prefix_bound {A : Nat → Prop} {T : List Nat} {t n : Nat}
    (g : Good T t) (sub : ∀ x ∈ T, A x) :
    T.length ≤ count A n + r (t-n) := by
  classical
  have le : pre T n ≤ count A n := by
    unfold pre count
    apply (g.1.sublist (List.filter_sublist ..)).length_le_of_subset
    intro x hx
    obtain ⟨hx,h⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true h),decide_eq_true (sub x hx)⟩
  by_cases h : n ≤ t
  · have := trunc g h
    omega
  · have eq : T.filter (fun x => decide (x < n)) = T := by
      apply List.filter_eq_self.mpr
      intro x hx
      have := g.2.1 x hx
      exact decide_eq_true (by omega)
    unfold pre at le
    rw [eq] at le
    omega

theorem settle {m s e d c n : Nat} (h : Rich m s e) (k : Nat)
    (ht : n ≤ (k+1)*m)
    (pay : 4*s+k*r m ≤ 4*c+r ((k+1)*m-n)+r m+4*d) :
    r n + e ≤ 4*c+4*d := by
  have g := grow h k n ht

  omega

theorem first {m e d n : Nat} {S B : List Nat} {A : Nat → Prop}
    (hs : Good S m) (hb : Good B m) (h : Rich m S.length e)
    (lossB : r m ≤ B.length+d) (lo : m ≤ n) (hi : n ≤ 3*m)
    (sub : ∀ x ∈ joinBlock S B m, A x) :
    r n + e ≤ 4 * count A n + 4*d := by
  by_cases u : n ≤ 2*m
  · have le := prefix_bound (n:=n) hs (fun x hx => sub x (List.mem_append.mpr (.inl hx)))
    have a := r_le (m-n)
    have b := half h
    have := mono u
    have := twice m
    omega
  · have b := prefix_bound (n:=n) (glue hs hb) sub
    simp only [joinBlock,List.length_append,List.length_map] at b
    apply settle h 2 hi
    rw [show 2+1=3 by decide]
    have := mono (show 3*m-n ≤ m by omega)
    omega

noncomputable def D (m : Nat) := 9*r m-r (9*m)
noncomputable def step (m : Nat) (S : List Nat) := add m S (extremal (9*m))

theorem stepGood {m : Nat} {S : List Nat} (hs : Good S m) :
    Good (step m S) (11*m) := good hs (extremal_spec _).1

theorem size (m : Nat) (S : List Nat) :
    S.length+6*r m ≤ (step m S).length+D m := by
  obtain ⟨g,eq⟩ := extremal_spec (9*m)
  have l := loss g
  have := scale m
  simp only [step,add,joinBlock,List.length_append,List.length_map,D]
  omega

theorem reserve {m : Nat} {S : List Nat} (h : Rich m S.length 0) (small : 100*D m ≤ r m) :
    Rich (11*m) (step m S).length (r (11*m)/4) := by
  have := size m S
  have a := burstRich (b:=(step m S).length-S.length) h (by omega)
  rwa [show S.length+((step m S).length-S.length)=(step m S).length by omega] at a

theorem cuts {m n e : Nat} {S : List Nat} {A : Nat → Prop} (hs : Good S m)
    (h : Rich m S.length e) (lo : m ≤ n) (hi : n ≤ 11*m)
    (sub : ∀ x ∈ step m S, A x) :
    r n + e ≤ 4*count A n + 4*D m := by
  by_cases early : n ≤ 3*m
  · let B := extremal (9*m)
    let T := B.filter (fun x => decide (x < m))
    have hb : Good B (9*m) := (extremal_spec _).1
    have ht : Good T m := by
      refine ⟨hb.1.sublist (List.filter_sublist ..), ?_, ?_⟩
      · intro x hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      · intro x hx y hy z hz
        exact hb.2.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 z (List.mem_filter.mp hz).1
    have bl : r m ≤ T.length+D m := by
      have eq : B.length = r (9*m) := (extremal_spec _).2
      have a : B.length ≤ T.length+r (8*m) :=
        (cut m (8*m) B (by rwa [show m+8*m=9*m by omega])).2
      have := mul_le 8 m
      unfold D
      omega
    apply first hs ht h bl lo early
    intro x hx
    apply sub
    apply List.mem_append.mpr
    rcases List.mem_append.mp hx with u | u
    · exact .inl u
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u
    obtain ⟨ha,t⟩ := List.mem_filter.mp ha
    exact .inr (List.mem_map.mpr ⟨a,List.mem_filter.mpr
      ⟨ha,decide_eq_true (Or.inl (of_decide_eq_true t))⟩,rfl⟩)
  · have b := prefix_bound (n:=n) (stepGood hs) sub
    have z := size m S
    by_cases u : n ≤ 6*m
    · have same : pre (step m S) (6*m) ≤ count A n := by
        classical
        unfold pre count
        apply ((stepGood hs).1.sublist (List.filter_sublist ..)).length_le_of_subset
        intro x hx
        obtain ⟨hx,t⟩ := List.mem_filter.mp hx
        have t' := of_decide_eq_true t
        refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,decide_eq_true (sub x hx)⟩
        rcases List.mem_append.mp hx with a | a
        · have := hs.2.1 x a
          omega
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
        have hv' : v < m ∨ 4*m ≤ v := of_decide_eq_true (List.mem_filter.mp hv).2
        omega
      have tail := trunc (stepGood hs) (show 6*m ≤ 11*m by omega)
      rw [show 11*m-6*m=5*m by omega] at tail
      have := mul_le 5 m
      have := mul_le 6 m
      have := mono u
      have := half h
      omega
    · apply settle h 10 hi
      rw [show 10+1=11 by decide]
      have := mono (show 11*m-n ≤ 5*m by omega)
      have := mul_le 5 m
      omega

#print axioms cuts
#print axioms reserve
end Burst
