import Blocks
import Costs

/-! Uniform prefix comparison with the maximum at the actual length. -/
namespace ScaleGrowth
set_option maxHeartbeats 3000000

private theorem tail_bound {k : Nat} (hk : 0 < k) {f : Nat → Bool}
    (hf : Free k f) {a b : Nat} (h : a ≤ b) :
    count f b ≤ count f a + r k (b-a) := by
  have c := cut f a (b-a)
  rw [Nat.add_sub_of_le h] at c
  rw [c]
  apply Nat.add_le_add_left
  apply cap hk
  intro x d hd hit
  apply hf (a+x) d hd
  intro i hi
  rw [Nat.add_assoc]
  exact hit i hi

def Shells (k : Nat) (f : Nat → Bool) : Prop :=
  ∀ j x : Nat, x < 2^j →
    f (2^j+x) = (if x < gap k (2^j) then false else T k (2^j) x)

private theorem deleted {k : Nat} (hk : 0 < k) {f : Nat → Bool}
    (hf : Shells k f) (j x : Nat) (hx : x ≤ 2^j) :
    count (T k (2^j)) x ≤ count (fun i => f (2^j+i)) x + r k (gap k (2^j)) := by
  induction x with
  | zero => simp [count]
  | succ x ih =>
    by_cases h : x < gap k (2^j)
    · have u := mono (k:=k) hk (a:=x+1) (b:=gap k (2^j)) h
      have v := cap hk (x+1) (T_free hk (2^j))
      omega
    · have c := ih (by omega)
      rw [count, count.eq_2 (fun i => f (2^j+i)), hf j x hx, ite_eq_right h]
      omega

/-- Prefix cost through a possibly incomplete last block. -/
theorem prefix_cost {k p : Nat} (hp : IsPrime p) (h : p ≤ k-1)
    {f : Nat → Bool} (hf : Shells k f) (j x : Nat) (hx : x ≤ 2^j) :
    (p-1)*(count f (2^j) + r k (2^j)) ≤
      (p-1)*(count f (2^j+x) + r k (2^j-x)) + 2*r k (2^j) := by
  have pp := hp.1
  have hk : 0 < k := by omega
  have a := deleted hk hf j x hx
  have b := tail_bound hk (T_free hk (2^j)) hx
  rw [T_count hk] at b
  have c : count f (2^j) + r k (2^j) ≤
      count f (2^j+x) + r k (2^j-x) + r k (gap k (2^j)) := by
    rw [cut]
    omega
  have u := Nat.mul_le_mul_left (p-1) c
  rw [Nat.mul_add _ _ (r k (gap k (2^j)))] at u
  exact Nat.le_trans u (Nat.add_le_add_left (gap_cost hp (by omega) h) _)

theorem whole_cost {k p : Nat} (hp : IsPrime p) (h : p ≤ k-1)
    {f : Nat → Bool} (hf : Shells k f) (j : Nat) :
    (p-1)*count f (2^j) + (p-3)*r k (2^j) ≤ (p-1)*count f (2^(j+1)) := by
  have pp := hp.1
  have hk : 0 < k := by omega
  have rz : r k 0 = 0 := full hk
  have u := prefix_cost hp h hf j (2^j) (Nat.le_refl _)
  rw [Nat.sub_self,rz,Nat.add_zero,Nat.mul_add,show 2^j+2^j = 2^(j+1) by rw [Nat.pow_succ,Nat.mul_two]] at u
  by_cases small : p = 2
  · have c := cut f (2^j) (2^j)
    rw [show 2^j+2^j = 2^(j+1) by rw [Nat.pow_succ,Nat.mul_two]] at c
    simp only [small]
    omega
  · have eq : p-1 = p-3 + 2 := by omega
    have v := congrArg (fun n => n*r k (2^j)) eq
    simp only [Nat.add_mul] at v
    omega

/-- At an endpoint the cost of all preceding gaps is already accounted for. -/
theorem endpoint {k p : Nat} (hp : IsPrime p) (h : p ≤ k-1)
    {f : Nat → Bool} (h0 : f 0 = true) (hf : Shells k f) (j : Nat) :
    (p-3)*r k (2^j) ≤ (p-1)*count f (2^j) := by
  have pp := hp.1
  have hk : 0 < k := by omega
  induction j with
  | zero =>
    rw [Nat.pow_zero,full (by omega),count,h0,count]
    simp [Bool.toNat]
    omega
  | succ j ih =>
    have c := subadd (k:=k) hk (2^j) (2^j)
    rw [show 2^j+2^j = 2^(j+1) by rw [Nat.pow_succ,Nat.mul_two]] at c
    have b := Nat.mul_le_mul_left (p-3) c
    rw [Nat.mul_add] at b
    have a := whole_cost hp h hf j
    omega

/-- Propagate the cut back to the first dyadic length B with x ≤ B.
There the split cost is at most 2 r(B) ≤ 4 r(x). -/
theorem cut_back {k p : Nat} (hp : IsPrime p) (h : p ≤ k-1)
    {f : Nat → Bool} (h0 : f 0 = true) (hf : Shells k f)
    (j x : Nat) (hx : x ≤ 2^j) :
    (p-3)*(r k x + r k (2^j-x)) ≤ (p-1)*count f (2^j) + 4*r k x := by
  have pp := hp.1
  have hk : 0 < k := by omega
  have base (i : Nat) (a : x ≤ 2^i) (b : 2^i ≤ x+x) :
      (p-3)*(r k x + r k (2^i-x)) ≤ (p-1)*count f (2^i) + 4*r k x := by
    have u := split_cost hp (by omega : p ≤ k) a
    have v := subadd (k:=k) hk x (2^i-x)
    rw [Nat.add_sub_of_le a] at v
    have w := endpoint hp h h0 hf i
    have y := mono (k:=k) hk b
    have z := subadd (k:=k) hk x x
    by_cases small : p = 2
    · simp only [small]; omega
    have e : p-1 = p-3+2 := by omega
    have e' : p+1 = p-3+4 := by omega
    rw [e,e',Nat.add_mul,Nat.add_mul] at u
    omega
  induction j with
  | zero =>
    by_cases x0 : x = 0
    · subst x
      rw [show r k 0 = 0 from full hk, Nat.zero_add, Nat.sub_zero]
      have c := endpoint hp h h0 hf 0
      omega
    exact base 0 hx (by simp; omega)
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_two] at hx
    by_cases mid : x ≤ 2^j
    · have u := ih mid
      have v := subadd (k:=k) hk (2^j-x) (2^j)
      rw [show 2^j-x+2^j = 2^(j+1)-x by rw [Nat.pow_succ]; omega] at v
      have w := Nat.mul_le_mul_left (p-3) v
      rw [Nat.mul_add] at w u ⊢
      have c := whole_cost hp h hf j
      omega
    · exact base (j+1) (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)

end ScaleGrowth
