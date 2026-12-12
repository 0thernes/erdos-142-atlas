import Leaf

/-! A disjoint union of leaves. The four indices X, Y, Z, W are
the three level sizes and the sum of blocked-site counts on the
middle level. All inequalities are exact over the natural numbers. -/
namespace Mixture
open Leaf
set_option maxHeartbeats 1000000

inductive Layers (k L h u : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil : Layers k L h u 0 0 0 0
  | cons {X Y Z W s m z : Nat} {g : List Nat} {rows : List Row}
      (tail : Layers k L h u X Y Z W) (sites : m+s = k) (small : s ≤ L)
      (incidence : (rows.flatMap Prod.snd).Perm
        (g.flatMap (fun a => List.replicate a a)))
      (step : ∀ r ∈ rows, Local m h u r)
      (next : additions rows = (m+1)*z) :
      Layers k L h u (g.length+X) (rows.length+Y) (z+Z) (blocks u rows+W)

private theorem four (a b : Nat) : 4*a*b ≤ (a+b)^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact Nat.le_trans (Nat.le_add_right _ (d*d)) (Nat.le_of_eq (by grind))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact Nat.le_trans (Nat.le_add_right _ (d*d)) (Nat.le_of_eq (by grind))

private theorem join {k x y a X Y A : Nat}
    (hy : k^2*y^2 ≤ x*a) (hY : k^2*Y^2 ≤ X*A) :
    k^2*(y+Y)^2 ≤ (x+X)*(a+A) := by
  have sq : (2*k^2*y*Y)^2 ≤ (x*A+X*a)^2 := by
    calc
      _ = 4*((k^2*y^2)*(k^2*Y^2)) := by grind
      _ ≤ 4*((x*a)*(X*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hy hY)
      _ = 4*(x*A)*(X*a) := by grind
      _ ≤ _ := four _ _
  have cross : 2*k^2*y*Y ≤ x*A+X*a := by
    apply Nat.le_of_not_lt
    intro contra
    rw [Nat.pow_two (2*k^2*y*Y), Nat.pow_two (x*A+X*a)] at sq
    exact Nat.not_lt_of_le sq (Nat.mul_lt_mul_of_lt_of_lt contra contra)
  calc
    _ = k^2*y^2 + k^2*Y^2 + 2*k^2*y*Y := by grind
    _ ≤ x*a + X*A + (x*A + X*a) := Nat.add_le_add (Nat.add_le_add hy hY) cross
    _ = _ := by grind

private theorem liftBound {k s m L h x y z w : Nat}
    (hk : 2*L < k) (sites : m+s = k) (small : s ≤ L)
    (localBound : m^2*y^2 ≤ x*(m*((m+1)*z+y)+(h-1)*w)) :
    k^2*y^2 ≤ x*(k*y+k*(k+1)*z+2*L*(y+z)+4*(h-1)*w) := by
  have p : 0 < m := by omega
  have a := Nat.mul_le_mul_right s (show k ≤ 2*m by omega)
  have b := Nat.mul_le_mul_left (2*m) small
  have c : k^2 ≤ m*k + m*(2*L) := by
    calc
      _ = m*k+k*s := by rw [← sites]; grind
      _ ≤ m*k+2*m*L := Nat.add_le_add_left (Nat.le_trans a b) _
      _ = _ := by grind
  have d : k^2 ≤ m^2*4 := by
    have z' : k ≤ 2*m := by omega
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul z' z') (Nat.le_of_eq (by grind))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p p)
  calc
    _ = k^2*(m^2*y^2) := by grind
    _ ≤ k^2*(x*(m*((m+1)*z+y)+(h-1)*w)) := Nat.mul_le_mul_left _ localBound
    _ = x*(m^2*k^2*z + k^2*(m*(y+z)) + k^2*((h-1)*w)) := by grind
    _ ≤ x*(m^2*k^2*z + (m*k+m*(2*L))*(m*(y+z)) + m^2*4*((h-1)*w)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ c) _) (Nat.mul_le_mul_right _ d))
    _ = _ := by grind

private theorem padded {rows : List Row} {m h u : Nat}
    (step : ∀ r ∈ rows, Local m h u r) :
    blocks u rows + additions rows = u*rows.length := by
  induction rows with
  | nil => simp [blocks,additions]
  | cons r l ih =>
    have a := (step r (by simp)).1
    have b := ih (fun v hv => step v (List.mem_cons_of_mem _ hv))
    simp only [blocks,additions,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at b ⊢
    omega

theorem bound {k L h u X Y Z W : Nat} (hk : 2*L < k)
    (family : Layers k L h u X Y Z W) :
    k^2*Y^2 ≤ X*(k*Y+k*(k+1)*Z+2*L*(Y+Z)+4*(h-1)*W) ∧
    W+(k+1)*Z ≤ u*Y+L*Z := by
  induction family with
  | nil => simp
  | @cons X Y Z W s m z g rows _ sites small inc step next ih =>
    have a := Leaf.bound m h u g rows inc step
    rw [next] at a
    have both := join (liftBound hk sites small a) ih.1
    have pad := padded step
    rw [next] at pad
    have sz := Nat.mul_le_mul_right z small
    constructor
    · exact Nat.le_trans both (Nat.le_of_eq (by grind))
    · have h₁ : (k+1)*z = (m+1)*z + s*z := by rw [← sites]; grind
      rw [Nat.mul_add (k+1),Nat.mul_add u,Nat.mul_add L]
      omega

#print axioms bound
end Mixture
