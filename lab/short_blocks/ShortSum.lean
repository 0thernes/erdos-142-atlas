import ShortBlocks

/-! Control two complementary pieces by all preceding blocks. -/
namespace ShortBlocks
open ScaleGrowth
set_option maxHeartbeats 2000000

noncomputable def mass (k n j : Nat) := count (pick k n) (width n (2^j))

theorem base {k n : Nat} (hn : 3 ≤ n) : mass k n 0 = 4 := by
  have h (t : Nat) (ht : t ≤ n+2) : count (pick k n) t = min 4 t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [count, ih (by omega), pick, ite_eq_left (by omega)]
      by_cases lt : t < 4
      · simp only [decide_eq_true lt]; simp [Bool.toNat]; omega
      · simp only [decide_eq_false lt]; simp [Bool.toNat]; omega
  unfold mass width
  rw [Nat.pow_zero,Nat.mul_one,h _ (Nat.le_refl _)]
  omega

theorem read_block {k n j : Nat} (hn : 3 ≤ n) {x : Nat} (hx : x ≤ 4*2^j) :
    count (pick k n) (2*n*2^j+x) = mass k n j + count (T k (4*2^j)) x := by
  obtain ⟨a,b,_⟩ := geom (w:=2^j) hn
  induction x with
  | zero =>
    have e (t : Nat) (lo : width n (2^j) ≤ t) (hi : t ≤ 2*n*2^j) :
        count (pick k n) t = mass k n j := by
      induction t with
      | zero =>
        have v := Nat.mul_le_mul_left (n+2) (show 1 ≤ (2:Nat)^j from Nat.pow_pos (by decide))
        unfold width at lo
        omega
      | succ t ih =>
        by_cases et : t+1 = width n (2^j)
        · rw [et]; rfl
        rw [count, ih (by omega) (by omega), on_block (j:=j) (by omega) (by omega),
          ite_eq_left (by omega)]
        rfl
    exact e _ a (Nat.le_refl _)
  | succ x ih =>
    rw [← Nat.add_assoc, count, ih (by omega), on_block (j:=j) (by omega) (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel_left, count.eq_2 (T k (4*2^j)) x, Nat.add_assoc]

theorem next {k n : Nat} (hk : 0 < k) (hn : 3 ≤ n) (j : Nat) :
    mass k n (j+1) = mass k n j + r k (4*2^j) := by
  have h := read_block (k:=k) (j:=j) hn (Nat.le_refl _)
  rw [(geom hn).2.1, T_count hk] at h
  unfold mass width at *
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  exact h

theorem ceiling {k : Nat} (hk : 0 < k) (t : Nat) : r k t ≤ t :=
  (T_count hk t) ▸ count_le (T k t) t

theorem two_parts {k n : Nat} (hk : 0 < k) (hn : 3 ≤ n)
    (j a b : Nat) (h : a+b = 4*2^j) : r k a + r k b ≤ mass k n j := by
  induction j generalizing a b with
  | zero =>
    rw [base hn]
    have p := ceiling hk a
    have q := ceiling hk b
    omega
  | succ j ih =>
    rw [next hk hn]
    rw [Nat.pow_succ] at h
    let L := 4*2^j
    have peel (x : Nat) (hx : L ≤ x) : r k x ≤ r k (x-L)+r k L := by
      have z := subadd hk (x-L) L
      rwa [Nat.sub_add_cancel hx] at z
    by_cases big : L ≤ a
    · have u := peel a big
      have v := ih (a-L) b (by unfold L at *; omega)
      unfold L at *
      omega
    · have u := peel b (by unfold L at *; omega)
      have v := ih a (b-L) (by unfold L at *; omega)
      unfold L at *
      omega

theorem full_le {k n : Nat} (hk : 0 < k) (hn : 3 ≤ n) (j : Nat) :
    r k (4*2^j) ≤ mass k n j := by
  have e := two_parts hk hn j (4*2^j) 0 rfl
  omega

private theorem strip {k n : Nat} (hk : 0 < k) (hn : 3 ≤ n) (j d a b : Nat)
    (h : a+b = (d+1)*(4*2^j)) :
    r k a + r k b ≤ d*r k (4*2^j) + mass k n j := by
  induction d generalizing a b with
  | zero =>
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at *
    exact two_parts hk hn j a b h
  | succ d ih =>
    rw [Nat.succ_mul] at h ⊢
    let L := 4*2^j
    have v := Nat.mul_le_mul_right L (show 1 ≤ d+1 by omega)
    have peel (x : Nat) (hx : L ≤ x) : r k x ≤ r k (x-L)+r k L := by
      have z := subadd hk (x-L) L
      rwa [Nat.sub_add_cancel hx] at z
    by_cases big : L ≤ a
    · have u := peel a big
      have z := ih (a-L) b (by unfold L at *; omega)
      unfold L at *
      omega
    · have u := peel b (by unfold L at *; omega)
      have z := ih a (b-L) (by unfold L at *; omega)
      unfold L at *
      omega

theorem scaled {k n : Nat} (hk : 0 < k) (hn : 3 ≤ n) (j a b : Nat)
    (h : a+b = 2*n*2^j) : 2*(r k a+r k b) ≤ n*mass k n j := by
  cases j with
  | zero =>
    rw [base hn]
    have p := ceiling hk a
    have q := ceiling hk b
    omega
  | succ j =>
    rw [next hk hn]
    have e : a+b = (n-1+1)*(4*2^j) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n),h,Nat.pow_succ, show 4 = 2*2 by decide]
      ac_rfl
    have u := strip hk hn j (n-1) a b e
    have v := Nat.mul_le_mul_left (n-2) (full_le hk hn j)
    rw [Nat.sub_mul,Nat.sub_mul] at v
    rw [Nat.sub_mul] at u
    have w := Nat.mul_le_mul_right (r k (4*2^j)) hn
    have z := Nat.mul_le_mul_right (mass k n j) hn
    rw [Nat.mul_add n (mass k n j)]
    omega

end ShortBlocks
#print axioms ShortBlocks.two_parts
#print axioms ShortBlocks.scaled
