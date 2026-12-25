import Lean
set_option autoImplicit false
namespace PaleyProductBarrier

structure Component where
  qcard : Nat
  base : Nat
  height : Nat
  depth : Nat
  weight : Nat

def cardProd (xs : List Component) : Nat := (xs.map fun c => c.qcard ^ c.depth).prod
def baseProd (xs : List Component) : Nat := (xs.map fun c => c.base ^ c.depth).prod
def weights (xs : List Component) : Nat := (xs.map Component.weight).sum

theorem pow_swap (a b c : Nat) : (a^b)^c = (a^c)^b := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b c]

theorem component_bound (c : Component) (p q L H : Nat)
    (hbase : c.qcard^(q*L) ≤ c.base^(p*L)*c.height^(p*c.weight))
    (hH : c.height^c.depth ≤ H) :
    (c.qcard^c.depth)^(q*L) ≤ (c.base^c.depth)^(p*L)*H^(p*c.weight) := by
  calc
    (c.qcard^c.depth)^(q*L) = (c.qcard^(q*L))^c.depth := pow_swap _ _ _
    _ ≤ (c.base^(p*L)*c.height^(p*c.weight))^c.depth := Nat.pow_le_pow_left hbase _
    _ = (c.base^c.depth)^(p*L)*(c.height^c.depth)^(p*c.weight) := by
      rw [Nat.mul_pow, pow_swap c.base, pow_swap c.height]
    _ ≤ (c.base^c.depth)^(p*L)*H^(p*c.weight) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)

theorem aggregate_bound (xs : List Component) (p q L H : Nat)
    (hbase : ∀ c ∈ xs, c.qcard^(q*L) ≤ c.base^(p*L)*c.height^(p*c.weight))
    (hH : ∀ c ∈ xs, c.height^c.depth ≤ H) :
    (cardProd xs)^(q*L) ≤ (baseProd xs)^(p*L)*H^(p*weights xs) := by
  induction xs with
  | nil => simp [cardProd, baseProd, weights]
  | cons c xs ih =>
    have hc := component_bound c p q L H (hbase c (by simp)) (hH c (by simp))
    have ht := ih (fun d hd => hbase d (List.mem_cons_of_mem c hd)) (fun d hd => hH d (List.mem_cons_of_mem c hd))
    simp only [cardProd,baseProd,weights,List.map_cons,List.prod_cons,List.sum_cons] at *
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_add, Nat.pow_add]
    calc
      (c.qcard^c.depth)^(q*L)*((xs.map fun c => c.qcard^c.depth).prod)^(q*L) ≤
          ((c.base^c.depth)^(p*L)*H^(p*c.weight)) * (((xs.map fun c => c.base^c.depth).prod)^(p*L)*H^(p*(xs.map Component.weight).sum)) := Nat.mul_le_mul hc ht
      _ = _ := by ac_rfl

theorem budget_barrier (xs : List Component) (p q L H : Nat)
    (hL : 0 < L) (hpos : 0 < H) (hweight : weights xs ≤ L)
    (hbase : ∀ c ∈ xs, c.qcard^(q*L) ≤ c.base^(p*L)*c.height^(p*c.weight))
    (hH : ∀ c ∈ xs, c.height^c.depth ≤ H) :
    (cardProd xs)^q ≤ (baseProd xs * H)^p := by
  have h := aggregate_bound xs p q L H hbase hH
  have hw : H^(p*weights xs) ≤ H^(p*L) := Nat.pow_le_pow_right hpos (Nat.mul_le_mul_left p hweight)
  have hh : (cardProd xs)^(q*L) ≤ (baseProd xs)^(p*L)*H^(p*L) := Nat.le_trans h (Nat.mul_le_mul_left _ hw)
  rw [← Nat.mul_pow, Nat.pow_mul, Nat.pow_mul] at hh
  exact Nat.le_of_not_gt (fun bad => Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left bad (by omega)))

def six (n1 n2 n3 n4 n5 n6 : Nat) : List Component :=
  [⟨6,9,2,n1,14⟩,⟨21,49,3,n2,8⟩,⟨44,121,4,n3,9⟩,
   ⟨217,961,7,n4,8⟩,⟨531,3481,9,n5,5⟩,⟨1133,10609,11,n6,3⟩]

def heightSum (n1 n2 n3 n4 n5 n6 : Nat) : Nat :=
  1+(2^n1-1)+(3^n2-1)+(4^n3-1)+(7^n4-1)+(9^n5-1)+(11^n6-1)

-- Exact power inequalities for the six fixed Paley chain free-digit factors.
set_option exponentiation.threshold 12000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem component_certificates (n1 n2 n3 n4 n5 n6 : Nat) :
    ∀ c ∈ six n1 n2 n3 n4 n5 n6,
      c.qcard^(250*47) ≤ c.base^(187*47)*c.height^(187*c.weight) := by
  intro c hc
  simp only [six,List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with h|h|h|h|h|h <;> subst c
  · change 6^(250*47) ≤ 9^(187*47)*2^(187*14); decide
  · change 21^(250*47) ≤ 49^(187*47)*3^(187*8); decide
  · change 44^(250*47) ≤ 121^(187*47)*4^(187*9); decide
  · change 217^(250*47) ≤ 961^(187*47)*7^(187*8); decide
  · change 531^(250*47) ≤ 3481^(187*47)*9^(187*5); decide
  · change 1133^(250*47) ≤ 10609^(187*47)*11^(187*3); decide

theorem height_sum_bound (n1 n2 n3 n4 n5 n6 : Nat) :
    ∀ c ∈ six n1 n2 n3 n4 n5 n6, c.height^c.depth ≤ heightSum n1 n2 n3 n4 n5 n6 := by
  intro c hc
  simp only [six,List.mem_cons,List.mem_nil_iff,or_false] at hc
  have h1 : 0 < 2^n1 := Nat.pow_pos (by decide)
  have h2 : 0 < 3^n2 := Nat.pow_pos (by decide)
  have h3 : 0 < 4^n3 := Nat.pow_pos (by decide)
  have h4 : 0 < 7^n4 := Nat.pow_pos (by decide)
  have h5 : 0 < 9^n5 := Nat.pow_pos (by decide)
  have h6 : 0 < 11^n6 := Nat.pow_pos (by decide)
  rcases hc with h|h|h|h|h|h <;> subst c <;> simp only [heightSum] <;> omega

theorem six_budget (n1 n2 n3 n4 n5 n6 : Nat) : weights (six n1 n2 n3 n4 n5 n6)=47 := by
  simp [weights,six]

theorem six_paley_product_barrier (n1 n2 n3 n4 n5 n6 : Nat) :
    (cardProd (six n1 n2 n3 n4 n5 n6))^250 ≤
    (baseProd (six n1 n2 n3 n4 n5 n6)*heightSum n1 n2 n3 n4 n5 n6)^187 := by
  apply budget_barrier (six n1 n2 n3 n4 n5 n6) 187 250 47 _ (by decide)
  · unfold heightSum; omega
  · rw [six_budget]
    exact Nat.le_refl _
  · exact component_certificates n1 n2 n3 n4 n5 n6
  · exact height_sum_bound n1 n2 n3 n4 n5 n6

/-- If a rational exponent is excluded by a finite rate upper bound, every
strictly larger rational exponent fails the same cardinality comparison. -/
theorem exclude_higher_rate (Q B p q p' q' : Nat) (hB : 1 < B)
    (h : Q^q ≤ B^p) (hr : p*q' < p'*q) : Q^q' < B^p' := by
  apply Nat.lt_of_not_ge
  intro hbad
  have hrev : B^(p'*q) ≤ B^(p*q') := by
    calc
      B^(p'*q) = (B^p')^q := Nat.pow_mul _ _ _
      _ ≤ (Q^q')^q := Nat.pow_le_pow_left hbad _
      _ = (Q^q)^q' := pow_swap _ _ _
      _ ≤ (B^p)^q' := Nat.pow_le_pow_left h _
      _ = B^(p*q') := (Nat.pow_mul _ _ _).symm
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hB hr) hrev

/-- The particular six fixed chain factors, with all word depths allowed and
    their canonical additive CRT height, cannot meet the merged starred rate test. -/
theorem six_cannot_reach_merged_rate (n1 n2 n3 n4 n5 n6 : Nat)
    (hNontrivial : 1 < baseProd (six n1 n2 n3 n4 n5 n6)*heightSum n1 n2 n3 n4 n5 n6) :
    (cardProd (six n1 n2 n3 n4 n5 n6))^1000000000000 <
    (baseProd (six n1 n2 n3 n4 n5 n6)*heightSum n1 n2 n3 n4 n5 n6)^758076596813 := by
  exact exclude_higher_rate _ _ 187 250 758076596813 1000000000000 hNontrivial
    (six_paley_product_barrier n1 n2 n3 n4 n5 n6) (by decide)

#print axioms exclude_higher_rate
#print axioms six_cannot_reach_merged_rate
#print axioms component_bound
#print axioms aggregate_bound
#print axioms budget_barrier
#print axioms component_certificates
#print axioms height_sum_bound
#print axioms six_budget
#print axioms six_paley_product_barrier
end PaleyProductBarrier
