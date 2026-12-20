import Pair
import Walk
import Barrier
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Strict
open Uniform Burst

noncomputable def R (i : Nat) := r (M i)
noncomputable def D3 (i : Nat) := d (M i)
noncomputable def D2 (i : Nat) := f (M i)

theorem line (i : Nat) (h : 10*G (i+1)<R (i+1)) :
    M (i+1)=3*M i ∧ R (i+1) ≤ 3*R i ∧ G (i+1)=G i+2*D3 i ∧
    D3 i+R (i+1)=3*R i := by
  obtain ⟨a,b,_⟩ := walk_small i h
  refine ⟨a,?_,b,?_⟩
  · unfold R
    rw [a]
    exact scale _
  · unfold D3 R d
    rw [a]
    have := scale (M i)
    omega

theorem growG (i : Nat) (p : 10*G (i+1)<R (i+1)) (q : 10*G (i+2)<R (i+2)) :
    301*G i ≤ 300*G (i+2) := by
  obtain ⟨a,_,b,c⟩ := line i p
  obtain ⟨u,_,v,w⟩ := line (i+1) q
  change G (i+2)=G (i+1)+2*D3 (i+1) at v
  change D3 (i+1)+R (i+2)=3*R (i+1) at w
  have no := (walk_small i p).2.2
  have big : G i < 200*D (M i) :=
    Nat.lt_of_not_ge (fun l => no (direct (walk_valid i) l))
  have e : r (9*M i) = R (i+2) := by
    unfold R
    rw [u,a,show 3*(3*M i)=9*M i by omega]
  unfold D at big
  rw [e] at big
  change G i < 200*(9*R i-R (i+2)) at big
  omega

theorem mustFail (i : Nat)
    (p : 10*G (i+1)<R (i+1)) (q : 10*G (i+2)<R (i+2))
    (t : 10*G (i+3)<R (i+3)) (tiny : 1000000*G (i+3) < R i)
    (smooth : ∃ j, 10000*R j ≤ G i ∧ M j*R i ≤ M i*R j ∧
      100000*(M i*R j) ≤ 100001*(M j*R i)) :
    17*(98*G i+200*D3 i+100*D2 (i+1)) <
      400*(6*D3 i+2*D3 (i+1)+D2 (i+2))+200*G i := by
  obtain ⟨a,_,b,c⟩ := line i p
  obtain ⟨u,_,v,w⟩ := line (i+1) q
  change G (i+2)=G (i+1)+2*D3 (i+1) at v
  change D3 (i+1)+R (i+2)=3*R (i+1) at w
  obtain ⟨_,_,z,_⟩ := line (i+2) t
  change G (i+3)=G (i+2)+2*D3 (i+2) at z
  have f2 : D2 (i+2) ≤ D3 (i+2) := fd _
  have six : 6*r (M i)-r (6*M i)=2*D3 i+D2 (i+1) := by
    have h : r (6*M i) ≤ 2*R (i+1) := by
      unfold R
      rw [a,show 6*M i=2*(3*M i) by omega]
      exact twice _
    have e : D2 (i+1) = 2*R (i+1)-r (6*M i) := by
      unfold D2 R f
      rw [a,show 6*M i=2*(3*M i) by omega]
    change 6*R i-r (6*M i)=_
    omega
  have eighteen : 18*r (M i)-r (18*M i)=6*D3 i+2*D3 (i+1)+D2 (i+2) := by
    have h : r (18*M i) ≤ 2*R (i+2) := by
      unfold R
      rw [u,a,show 18*M i=2*(3*(3*M i)) by omega]
      exact twice _
    have e : D2 (i+2) = 2*R (i+2)-r (18*M i) := by
      unfold D2 R f
      rw [u,a,show 18*M i=2*(3*(3*M i)) by omega]
    change 18*R i-r (18*M i)=_
    omega
  obtain ⟨j,hj,divi,sl⟩ := smooth
  apply Nat.lt_of_not_ge
  intro notFail
  apply (walk_small i p).2.2
  apply makePair (walk_valid i) _ _ (walk_valid j).pos hj divi sl
  · rw [six,eighteen]
    change 400*_+200*G i ≤ 17*(98*G i+100*_)
    omega
  · change 10000*G i ≤ R i
    omega
  · rw [eighteen]
    change 10000*_ ≤ R i
    omega

/-- A single infinite set beats one quarter of the true maximum at every length. -/
theorem strict_quarter :
    ∃ (A : Nat → Prop) (q : Nat), 0<q ∧ (∀ K, ∃ x, K ≤ x ∧ A x) ∧
      (∀ x y z, A x → A y → A z → x < y → y < z → x+z ≠ 2*y) ∧
      (∀ n, (q+1)*r n ≤ 4*q*count A n) := by
  apply walk_result
  apply barrier M R G D3 D2 (fun i => (walk_valid i).pos)
    (fun i => r_pos _ (walk_valid i).pos) (fun i => (walk_valid i).plus)
    walk_ini walk_rate _ growG (fun i => fd _) mustFail
  intro i
  by_cases h : 10*G (i+1)<R (i+1)
  · exact .inl (line i h)
  · exact .inr (Nat.le_of_not_gt h)

#print axioms strict_quarter
end Strict
