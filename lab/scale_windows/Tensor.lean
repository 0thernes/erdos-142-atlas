-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026.
import Interface
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SlotBound.Lift

private theorem firstTerms (v n : Nat) :
    v^(n+1) + (n+1)*v^n ≤ (v+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (v^(n+1) + (n+1)*v^n)*v + v^(n+1) := by
        rw [Nat.pow_succ v (n+1), Nat.succ_mul (n+1), Nat.add_mul (v^(n+1)),
          Nat.mul_assoc (n+1), ← Nat.pow_succ v n, Nat.add_assoc]
      _ ≤ (v+1)^(n+1)*v + (v+1)^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right v ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [Nat.pow_succ (v+1) (n+1),Nat.mul_succ]

private theorem rootBound {u v C : Nat} (vp : 0 < v)
    (all : ∀ d : Nat, u^(d+1) ≤ C*v^(d+1)) : u ≤ v := by
  apply Classical.byContradiction
  intro bad
  let d := C*v
  have h := Nat.le_trans (firstTerms v d)
    (Nat.le_trans (Nat.pow_le_pow_left (show v+1 ≤ u by omega) _) (all d))
  have m : (d+1)*v^d ≤ C*v^(d+1) := by omega
  rw [Nat.pow_succ, Nat.mul_comm (v^d), ← Nat.mul_assoc] at m
  have := Nat.le_of_mul_le_mul_right m (Nat.pow_pos vp)
  change d+1 ≤ d at this
  omega

private def pack (M : Nat) (A B : List Nat) :=
  (box A B).map (fun p => p.1 + M*p.2)

private theorem lenPack (M : Nat) (A B : List Nat) :
    (pack M A B).length = A.length * B.length := by simp [pack]

private theorem ndPack {M : Nat} {xs ys : List Nat} (nx : xs.Nodup)
    (ny : ys.Nodup) (small : ∀ x ∈ xs, x < M) : (pack M xs ys).Nodup := by
  apply nodupImage (ndBox nx ny)
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  have al : a < M := small a (memBox.mp hab).1
  have cl : c < M := small c (memBox.mp hcd).1
  change a+M*b=c+M*d at he
  have same : b=d := by
    by_cases h : b < d
    · have cmp := Nat.mul_le_mul_left M h
      rw [Nat.mul_succ] at cmp
      omega
    by_cases g : d < b
    · have cmp := Nat.mul_le_mul_left M g
      rw [Nat.mul_succ] at cmp
      omega
    omega
  subst d
  exact Prod.ext (by simp; omega) rfl

private theorem sitePack {A B : List Nat} {a c : Int} (M : Nat)
    (ha : a ∈ sitesOf A 1) (hc : c ∈ sitesOf B 1) :
    a+(M:Int)*c ∈ sitesOf (pack M A B) 1 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
  have mem : x+M*y ∈ pack M A B := List.mem_map.mpr ⟨(x,y),memBox.mpr ⟨hx,hy⟩,rfl⟩
  simpa using inSites 1 mem

private theorem stripPack {L x y : Nat} {h : Int} {A B : List Nat} (M : Nat)
    (cx : Strip A L h x) (cy : Strip B L h y) :
    Strip (pack M A B) L h (x+M*y) := by
  obtain ⟨a,b,ex,pa,rest⟩ := cx
  obtain ⟨c,d,ey,pc,other⟩ := cy
  have aff (i : Int) : a+M*c+i*(b+M*d) = a+i*b+M*(c+i*d) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm i (M:Int)]
    omega
  refine ⟨a+M*c,b+M*d,?_,sitePack M pa pc,?_⟩
  · rw [aff,ex,ey,Int.natCast_add,Int.natCast_mul]
  intro i lo hi
  obtain ⟨o,p⟩ := rest i lo hi
  obtain ⟨r,s⟩ := other i lo hi
  constructor
  · have eq := aff (-i)
    simp only [Int.neg_mul] at eq
    rw [Int.sub_eq_add_neg,eq]
    exact sitePack M o r
  · intro ne
    rw [aff]
    exact sitePack M (p ne) (s ne)

private theorem radix (xs : List Nat) : ∃ M : Nat, ∀ x ∈ xs, x < M := by
  induction xs with
  | nil => exact ⟨1, by simp⟩
  | cons a xs ih =>
    obtain ⟨m,lo⟩ := ih
    refine ⟨a+m+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := lo x h
      omega

/-- Tensor powers of fixed-slot strips remove every uniform multiplicative
    constant. The support lists may contain repetitions, whereas target
    lists are encoded injectively using a radix larger than every digit. -/
theorem tensor {L e f C : Nat} (u : StripBound L e f C) : StripBound L e f 1 := by
  intro xs nd A hm h hl hh cov
  obtain ⟨M,small⟩ := radix xs
  have powers (d : Nat) : ∃ ys B : List Nat, ys.Nodup ∧
      ys.length = xs.length^(d+1) ∧ B.length = A.length^(d+1) ∧
      ∀ y ∈ ys, Strip B L h y := by
    induction d with
    | zero => exact ⟨xs,A,nd,by simp,by simp,cov⟩
    | succ d ih =>
      obtain ⟨ys,B,ny,ly,lb,rows⟩ := ih
      refine ⟨pack M xs ys, pack M A B, ndPack nd ny small, ?_, ?_, ?_⟩
      · rw [lenPack,ly,Nat.pow_succ xs.length (d+1), Nat.mul_comm]
      · rw [lenPack,lb,Nat.pow_succ A.length (d+1), Nat.mul_comm]
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hz
      exact stripPack M (cov x (memBox.mp hxy).1) (rows y (memBox.mp hxy).2)
  rw [Nat.one_mul]
  apply rootBound (C := C) (Nat.pow_pos hm)
  intro d
  obtain ⟨ys,B,ny,ly,lb,rows⟩ := powers d
  have bound := u ys ny B (by rw [lb]; exact Nat.pow_pos hm) h hl hh rows
  rw [ly,lb,← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm (d+1) e, Nat.mul_comm (d+1) f,
    Nat.pow_mul, Nat.pow_mul] at bound
  exact bound

end SlotBound.Lift
#print axioms SlotBound.Lift.tensor
