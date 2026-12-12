import Extremal

/-! Counting labelled incidences by injection into a set of
colour-rank pairs. All ranges are half-open. -/
namespace Packing
open Interval

theorem pigeon {m n : Nat} {f : Nat → Nat}
    (hf : ∀ i, i < m → f i < n)
    (hi : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have ha := hf m (by omega)
    let g i := if f i = n-1 then f m else f i
    have hv (i : Nat) (h : i < m) : f i ≠ f m :=
      fun e => (Nat.ne_of_lt h) (hi i m (by omega) (by omega) e)
    have hu : ∀ i, i < m → g i < n-1 := by
      intro i h
      have := hf i (by omega)
      have := hv i h
      unfold g
      split <;> omega
    have hx : ∀ i j, i < m → j < m → g i = g j → i = j := by
      intro i j h k e
      have := hv i h
      have := hv j k
      apply hi i j (by omega) (by omega)
      unfold g at e
      split at e <;> split at e <;> omega
    have := ih hu hx
    omega

def pair (m a b : Nat) := a + m*b

theorem pair_lt {m n a b : Nat} (ha : a < m) (hb : b < n) :
    pair m a b < m*n := by
  have := Nat.mul_le_mul_left m (show b+1 ≤ n from hb)
  rw [Nat.mul_add, Nat.mul_one] at this
  unfold pair
  omega

theorem pair_inj {m a b c d : Nat} (ha : a < m) (hc : c < m)
    (e : pair m a b = pair m c d) : a = c ∧ b = d := by
  unfold pair at e
  rcases Nat.lt_trichotomy b d with h|h|h
  · have := pair_lt ha h
    unfold pair at this
    omega
  · subst d
    omega
  · have := pair_lt hc h
    unfold pair at this
    omega

theorem rectangle {m n t : Nat} (hm : 0 < m) {f : Nat → Nat → Nat}
    (hf : ∀ i j, i < m → j < n → f i j < t)
    (hi : ∀ i j a b, i < m → j < n → a < m → b < n →
      f i j = f a b → i = a ∧ j = b) : m*n ≤ t := by
  have hdiv (i : Nat) (h : i < m*n) : i/m < n := by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]; exact h
  apply pigeon (f:=fun i => f (i%m) (i/m))
  · intro i h
    exact hf _ _ (Nat.mod_lt _ hm) (hdiv i h)
  intro i j h k e
  obtain ⟨a,b⟩ := hi _ _ _ _ (Nat.mod_lt _ hm) (hdiv i h) (Nat.mod_lt _ hm) (hdiv j k) e
  calc
    i = i%m + m*(i/m) := (Nat.mod_add_div _ _).symm
    _ = j%m + m*(j/m) := by rw [a,b]
    _ = j := Nat.mod_add_div _ _

private theorem rank_strict {w : Word} {i n : Nat} (hi : i < n) (hw : w i = true) :
    count w i < count w n := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  have e : count w (i+1) = count w i + 1 := by rw [count, hw]; rfl
  rw [hj, count_add, e]
  omega

theorem ranked {w : Word} {k n i : Nat} (hw : Free k n w) (hi : i < n)
    (h : w i = true) : count w i < r k n :=
  Nat.lt_of_lt_of_le (rank_strict hi h) (bound hw)

theorem rank_inj {w : Word} {i j : Nat} (hi : w i = true) (hj : w j = true)
    (e : count w i = count w j) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := rank_strict h hi
    omega
  · exact h
  · have := rank_strict h hj
    omega

#print axioms rectangle
#print axioms ranked
#print axioms rank_inj
end Packing
