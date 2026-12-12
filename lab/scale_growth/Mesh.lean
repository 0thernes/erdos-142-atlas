import Growth

/-!
# Two close primes give a sharp density comparison
The finite proof for arbitrary lengths, including partial blocks.
See Growth.tex for the prime distribution input to the asymptotic consequence.
-/
namespace ScaleGrowth
set_option maxHeartbeats 3000000

theorem truncated {p k X : Nat} (hp : IsPrime p) (hk : p ≤ k)
    (gain : r k (X/p+1) ≠ r k (X/p)) :
    r k (X/p) * (p-1) + X%p ≤ r k X := by
  have pp := hp.1
  have pos : 0 < p := by omega
  have pk : 0 < k := by omega
  obtain ⟨f,h,e⟩ := achieve pk (X/p+1)
  have a := cap pk (X/p) h
  have m := mono pk (Nat.le_succ (X/p))
  change r k (X/p) ≤ r k (X/p+1) at m
  rw [count] at e
  have last : f (X/p) = true := by
    cases z : f (X/p) with
    | true => rfl
    | false => rw [z] at e; simp [Bool.toNat] at e; omega
  rw [last] at e
  have eq : count f (X/p) = r k (X/p) := by
    simp [Bool.toNat] at e
    omega
  have c := cap pk X (lift_free hk pos (prime_row hp) h)
  have z := Nat.mod_lt X pos
  have b : X/p*p + X%p = X := by rw [Nat.mul_comm,Nat.div_add_mod]
  have u := cut (liftSet p (row p) f) (X/p*p) (X%p)
  rw [b,lift_count p pos,row_count pp,eq] at u
  have tail : ∀ i, i < X%p → liftSet p (row p) f (X/p*p+i) = true := by
    intro i hi
    have hi' : i < p := by omega
    have a : (X/p*p+i)%p = i := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi']
    have v : (X/p*p+i)/p = X/p := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hi',Nat.zero_add]
    simp [liftSet,row,a,v,last,show i < p-1 by omega]
  rw [initial _ _ tail] at u
  exact Nat.le_trans (Nat.le_of_eq u.symm) c

/-- A modulus p can be charged at the common rate q/(q-1) if q ≤ p. -/
def Paid (k X p q a : Nat) : Prop :=
  (q-1)*p*r k a ≤ q*r k X ∧
  (q-1)*(p*r k a + X) ≤ q*r k X + (q-1)*p*a

theorem exchange (a b p q L R : Nat) (ha : a+1=p) (hb : b+1=q) (h : q ≤ p)
    (bound : L*a ≤ R) : b*p*L ≤ q*R := by
  have t : b*p ≤ q*a := by
    rw [←ha,←hb,Nat.mul_succ,Nat.succ_mul]
    omega
  have v := Nat.mul_le_mul_right L t
  have w := Nat.mul_le_mul_left q bound
  grind only

theorem budget {p q k : Nat} (hp : IsPrime p) (hq : 2 ≤ q)
    (h : q ≤ p) (hk : p ≤ k) (X : Nat) : ∃ a, Paid k X p q a := by
  have t := Nat.div_add_mod X p
  have b := Nat.mod_lt X (show 0 < p by omega)
  have dc : Digits p p (p-1) := ⟨row p,prime_row hp,row_count hp.1⟩
  have c := piece hk (by omega) (by omega) dc X
  have u := exchange (p-1) (q-1) p q _ _ (by omega) (by omega) h c
  by_cases same : r k (X/p+1) = r k (X/p)
  · refine ⟨X/p+1,?_,?_⟩
    · rw [same]; exact u
    · rw [same]
      have e : X ≤ p*(X/p+1) := by rw [Nat.mul_succ]; omega
      have v := Nat.mul_le_mul_left (q-1) e
      grind only
  · refine ⟨X/p,u,?_⟩
    have gain := truncated hp hk same
    have v := Nat.mul_le_mul_left q gain
    have w := exchange (p-1) (q-1) p q (r k (X/p)) _ (by omega)
      (by omega) h (Nat.le_refl _)
    have z := Nat.mul_le_mul_right (X%p) (Nat.sub_le q 1)
    have y := congrArg (fun n => (q-1)*n) t
    grind only

theorem spare {k N T : Nat} (hk : 0 < k) (h : T ≤ N) :
    r k N + T ≤ r k T + N := by
  have v := subadd hk T (N-T)
  rw [Nat.add_sub_of_le h] at v
  obtain ⟨f,_,e⟩ := achieve hk (N-T)
  have c := count_le f (N-T)
  omega

theorem two_costs {k X N p q i j a b : Nat}
    (hk : 0 < k) (hq : 0 < q) (A : Paid k X p q a) (B : Paid k X q q b)
    (cover : p*q*N ≤ (i*q+j*p)*X) :
    (q-1)*p*r k N ≤ (i*q+j*p)*r k X := by
  have ca := blocks (q:=a) hk (Nat.le_refl (i*a))
  have cb := blocks (q:=b) hk (Nat.le_refl (j*b))
  have cs := subadd hk (i*a) (j*b)
  apply Nat.le_of_mul_le_mul_left _ hq
  by_cases h : N ≤ i*a+j*b
  · have rle : r k N ≤ i*r k a+j*r k b := by
      have m := mono hk h
      omega
    have u := Nat.mul_le_mul_left (q*(q-1)*p) rle
    have v := Nat.mul_le_mul_left (i*q) A.1
    have w := Nat.mul_le_mul_left (j*p) B.1
    grind only
  · have rle : r k N + (i*a+j*b) ≤ i*r k a+j*r k b + N := by
      have m := spare hk (N:=N) (T:=i*a+j*b) (by omega)
      omega
    have u := Nat.mul_le_mul_left (q*(q-1)*p) rle
    have v := Nat.mul_le_mul_left (i*q) A.2
    have w := Nat.mul_le_mul_left (j*p) B.2
    have z := Nat.mul_le_mul_left (q-1) cover
    grind only

theorem grid (u s d X T : Nat) (lo : s*X ≤ T) (hi : T ≤ (s+u*d)*X) :
    ∃ j, j ≤ u ∧ T ≤ (s+j*d)*X ∧ (s+j*d)*X ≤ T+d*X := by
  induction u with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at hi
    exact ⟨0,Nat.le_refl _,by simpa using hi,by simp; omega⟩
  | succ u ih =>
    by_cases h : T ≤ (s+u*d)*X
    · obtain ⟨j,b,a,c⟩ := ih h
      exact ⟨j,by omega,a,c⟩
    · refine ⟨u+1,Nat.le_refl _,hi,?_⟩
      rw [Nat.succ_mul,←Nat.add_assoc,Nat.add_mul (s+u*d)]
      omega

theorem mesh {p q N X : Nat} (hx : 0 < X) (hp : q ≤ p) (span : X ≤ (p-q)*N) :
    ∃ i j, p*q*N ≤ (i*q+j*p)*X ∧ (i*q+j*p)*X ≤ p*q*N + (p-q)*X := by
  let u := p*N/X
  let d := p-q
  have hd : d+q=p := Nat.sub_add_cancel hp
  have r0 : u*X ≤ p*N := Nat.div_mul_le_self _ _
  have r1 : q*N ≤ u*X := by
    have t : d*N + q*N = p*N := by rw [←Nat.add_mul,hd]
    have m : u*X + (p*N)%X = p*N := by unfold u; rw [Nat.mul_comm,Nat.div_add_mod]
    have w := Nat.mod_lt (p*N) hx
    change X ≤ d*N at span
    omega
  have lo : (u*q)*X ≤ p*q*N := by
    have h := Nat.mul_le_mul_left q r0
    grind only
  have hi : p*q*N ≤ (u*q+u*d)*X := by
    have h := Nat.mul_le_mul_left p r1
    rw [←Nat.mul_add,Nat.add_comm q d,hd]
    grind only
  obtain ⟨j,hj,c,e⟩ := grid _ _ _ _ _ lo hi
  have eq : (u-j)*q+j*p = u*q+j*d := by
    have t := congrArg (fun n => n*q) (Nat.sub_add_cancel hj)
    have v := congrArg (fun n => j*n) hd
    grind only
  exact ⟨u-j,j,eq.symm ▸ c,by rw [eq]; exact e⟩

/-- Uniform two-prime comparison. All interval lengths are integral. -/
theorem compare {k p q N X : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (le : q ≤ p) (hk : p ≤ k) (hx : 0 < X) (span : X ≤ (p-q)*N) :
    (q-1)*p*X*r k N ≤ (p*q*N+(p-q)*X)*r k X := by
  obtain ⟨i,j,c,e⟩ := mesh hx le span
  obtain ⟨a,ha⟩ := budget hp hq.1 le hk X
  obtain ⟨b,hb⟩ := budget hq hq.1 (Nat.le_refl _) (Nat.le_trans le hk) X
  have pq := hq.1
  have z := two_costs (N:=N) (i:=i) (j:=j) (by omega) (by omega) ha hb c
  have v := Nat.mul_le_mul_left X z
  have t := Nat.mul_le_mul_right (r k X) e
  grind only


/-- Two prime intervals, stated in integers. The prime number theorem supplies
this hypothesis for every fixed positive C and t. -/
def Supply (C t : Nat) : Prop :=
  ∃ K, ∀ k, K ≤ k → ∃ p q, IsPrime p ∧ IsPrime q ∧ p ≤ k ∧ q+C ≤ p ∧
    (2*t+1)*k ≤ (2*t+2)*(q-1) ∧ (2*t+2)*C*(p-q) ≤ p

theorem error_bound {p q k X N t : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (le : q ≤ p) (hk : p ≤ k) (hx : 0 < X) (span : X ≤ (p-q)*N)
    (near : (2*t+1)*k ≤ (2*t+2)*(q-1)) (small : (2*t+2)*(p-q)*X ≤ p*N) :
    (t*k)*X*r k N ≤ (t*k+t+1)*N*r k X := by
  have a := compare hp hq le hk hx span
  let b := q-1
  have hb : b+1=q := Nat.sub_add_cancel (Nat.le_trans (by decide) hq.1)
  have pos : 0 < b := by have := hq.1; omega
  have pp : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  change b*p*X*r k N ≤ (p*q*N+(p-q)*X)*r k X at a
  change (2*t+1)*k ≤ (2*t+2)*b at near
  have c : (2*t+2)*(b*p*X*r k N) ≤
      ((2*t+2)*b+(2*t+3))*p*N*r k X := by
    have u := Nat.mul_le_mul_left (2*t+2) a
    have v := Nat.mul_le_mul_right (r k X) small
    rw [← hb] at u
    -- Keep the subtraction in small in the very same form.
    rw [← hb] at v
    grind only
  have d : t*k*(2*t+3) ≤ (t+1)*(2*t+2)*b := by
    have u := Nat.mul_le_mul_left (t+1) near
    grind only
  have u := Nat.mul_le_mul_left (t*k) c
  have v := Nat.mul_le_mul_right (p*N*r k X) d
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos
    (show 0 < 2*t+2 by omega) pos) pp)
  grind only

/-- The upper comparison, simultaneous over all positive X ≤ C*N. -/
theorem uniform_windows {C t : Nat} (supply : Supply C t) :
    ∃ K, ∀ k, K ≤ k → ∀ N X, 0 < X → X ≤ C*N →
      (t*k)*X*r k N ≤ (t*k+t+1)*N*r k X := by
  obtain ⟨K,h⟩ := supply
  refine ⟨K,?_⟩
  intro k hk N X hx hN
  obtain ⟨p,q,hp,hq,le,gap,near,fine⟩ := h k hk
  have span := Nat.le_trans hN (Nat.mul_le_mul_right N (show C ≤ p-q by omega))
  apply error_bound hp hq (by omega) le hx span near
  have a := Nat.mul_le_mul_left ((2*t+2)*(p-q)) hN
  have b := Nat.mul_le_mul_right N fine
  grind only

/-- The nearby lengths k-1 and k attain the asymptotic lower constant. -/
theorem witness_window {k : Nat} (hk : 3 ≤ k) :
    r k (k-1) = k-1 ∧ r k k = k-1 :=
  ⟨full (by omega),first_loss (by omega)⟩

#print axioms witness_window
#print axioms uniform_windows
#print axioms compare
end ScaleGrowth
