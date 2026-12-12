import Rectangle
import Count

/-!
  The number of b-row boards of width a with independent good rows is
  (ways k a)^b. Only horizontal progressions are forbidden.
-/
set_option autoImplicit false
namespace Triangle

def Sharp (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n →
    ways k n ^ p ≤ 2 ^ ((p+1)*rank k n)

def Board (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n → ∀ a : Nat, a ≤ n → n ≤ 2*a →
    ways k a ^ (p*(2*n-a)) ≤ 2 ^ ((p+1)*(n*rank k n))

variable {k : Nat}

theorem squareSharp (h : Board k) : Sharp k := by
  intro p
  obtain ⟨B,hB⟩ := h p
  refine ⟨B+1,?_⟩
  intro n hn
  have hs := hB n (by omega) n (by omega) (by omega)
  apply (Nat.pow_le_pow_iff_left (n:=n) (by omega)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul,
      show (p+1)*rank k n*n = (p+1)*(n*rank k n) by ac_rfl]
  rw [show 2*n-n=n by omega] at hs
  exact hs

theorem boardNear (hk : 3 ≤ k) (h : Board k) : NearRect k := by
  intro p
  obtain ⟨B,hB⟩ := h p
  refine ⟨B,?_⟩
  intro n hn a ha hb
  have hpow := Nat.le_trans (Nat.pow_le_pow_left (pow_rank hk a) _) (hB n hn a ha hb)
  rw [← Nat.pow_mul,show rank k a*(p*(2*n-a)) = p*((2*n-a)*rank k a) by ac_rfl] at hpow
  exact (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp hpow

theorem boardBound {p b r s w : Nat} (t : Nat) (ht : t = 3*p+1)
    (hc : w^t ≤ 2^((t+1)*r)) (hr : t*(b*r) ≤ (t+1)*s) :
    w^(p*b) ≤ 2^((p+1)*s) := by
  have ht0 : 0 < t := by omega
  have e : p*((t+1)*(t+1))+(3*p*p+3*p+1)=(p+1)*(t*t) := by
    rw [ht]
    grind
  have h : p*((t+1)*(t+1)) ≤ (p+1)*(t*t) := by omega
  apply (Nat.pow_le_pow_iff_left (n:=t*t) (Nat.ne_of_gt (Nat.mul_pos ht0 ht0))).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  calc
    _ = (w^t)^(p*b*t) := by rw [← Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ (2^((t+1)*r))^(p*b*t) := Nat.pow_le_pow_left hc _
    _ = 2^((p*(t+1))*(t*(b*r))) := by rw [← Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ 2^((p*(t+1))*((t+1)*s)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr)
    _ = 2^(p*((t+1)*(t+1))*s) := by congr 1; ac_rfl
    _ ≤ 2^((p+1)*(t*t)*s) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
    _ = _ := by congr 1; ac_rfl

theorem makeBoard (hr : NearRect k) (hs : Sharp k) : Board k := by
  intro p
  obtain ⟨B,hB⟩ := hr (3*p+1)
  obtain ⟨C,hC⟩ := hs (3*p+1)
  refine ⟨B+2*C,?_⟩
  intro n hn a ha hb
  exact boardBound (3*p+1) rfl (hC a (by omega)) (hB n (by omega) a ha hb)

theorem boardCriterion (hk : 3 ≤ k) : Board k ↔ (Double k ∧ Sharp k) :=
  ⟨fun h => ⟨(nearRectCriterion hk).mpr (boardNear hk h), squareSharp h⟩,
   fun h => makeBoard ((nearRectCriterion hk).mp h.1) h.2⟩

theorem weightedBoard (hk : 3 ≤ k) : Board k ↔ (Test k ∧ Sharp k) := by
  rw [boardCriterion hk,criterion hk]

#print axioms pow_rank
#print axioms boardCriterion
#print axioms weightedBoard
end Triangle
