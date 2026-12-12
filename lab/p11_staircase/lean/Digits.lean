import Lift

/-!
# Carry-free five-term progressions

The digits stored in the numeral are the doubled residues. The preimages
of those digits lie in the two intervals from Lift. The base must be odd.
All words are read least-significant digit first.
-/

namespace P11

def digitSum (Q : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + Q * digitSum Q n (fun i => f (i+1))

def GoodDigits (Q : Int) (n : Nat) (f : Nat → Int) : Prop :=
  ∀ i, i < n → ∃ x, InBand Q x ∧ f i = doubled Q x

private theorem cancelTwo {Q s : Int} (ho : Q % 2 = 1)
    (h : Q ∣ 2*s) : Q ∣ s := by
  obtain ⟨t, ht⟩ := h
  have hq : Q - (Q/2)*2 = 1 := by omega
  refine ⟨s - (Q/2)*t, ?_⟩
  calc
    s = (Q - (Q/2)*2)*s := by rw [hq, Int.one_mul]
    _ = Q*s - (Q/2)*(2*s) := by rw [Int.sub_mul, Int.mul_assoc]
    _ = Q*s - (Q/2)*(Q*t) := by rw [ht]
    _ = Q*(s - (Q/2)*t) := by grind

private theorem headMod {Q x y z a b c : Int} (ho : Q % 2 = 1)
    (h : doubled Q x + Q*a + (doubled Q z + Q*c) = 2*(doubled Q y + Q*b)) :
    Q ∣ x - 2*y + z := by
  apply cancelTwo ho
  refine ⟨(2*x)/Q + (2*z)/Q - 2*((2*y)/Q) - a - c + 2*b, ?_⟩
  unfold doubled at h
  have hx := Int.emod_add_mul_ediv (2*x) Q
  have hy := Int.emod_add_mul_ediv (2*y) Q
  have hz := Int.emod_add_mul_ediv (2*z) Q
  grind

private theorem removeHead {Q x y z a b c : Int} (hq : 1 < Q)
    (h : x + Q*a + (z + Q*c) = 2*(y + Q*b))
    (h0 : x + z = 2*y) : a + c = 2*b := by
  have hq' : Q ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left hq' (by grind)

private theorem goodTail {Q : Int} {n : Nat} {a : Nat → Int} (h : GoodDigits Q (n+1) a) :
    GoodDigits Q n (fun i => a (i+1)) :=
  fun i hi => h (i+1) (by omega)

/-- Every coordinate of an integer 5-AP of admissible words is an integer AP. -/
theorem digitAP {Q : Int} (hq : 1 < Q) (ho : Q % 2 = 1) {n : Nat}
    {a b c d e : Nat → Int}
    (ha : GoodDigits Q n a) (hb : GoodDigits Q n b) (hc : GoodDigits Q n c)
    (hd : GoodDigits Q n d) (he : GoodDigits Q n e)
    (habc : digitSum Q n a + digitSum Q n c = 2 * digitSum Q n b)
    (hbcd : digitSum Q n b + digitSum Q n d = 2 * digitSum Q n c)
    (hcde : digitSum Q n c + digitSum Q n e = 2 * digitSum Q n d) :
    ∀ i, i < n → a i + c i = 2*b i ∧ b i + d i = 2*c i ∧ c i + e i = 2*d i := by
  induction n generalizing a b c d e with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨x, hx, ax⟩ := ha 0 (by omega)
    obtain ⟨y, hy, by'⟩ := hb 0 (by omega)
    obtain ⟨z, hz, cz⟩ := hc 0 (by omega)
    obtain ⟨u, hu, du⟩ := hd 0 (by omega)
    obtain ⟨v, hv, ev⟩ := he 0 (by omega)
    simp only [digitSum, ax, by', cz, du, ev] at habc hbcd hcde
    obtain ⟨h₁, h₂, h₃⟩ := liftFive (by omega) hx hy hz hu hv
      (headMod ho habc) (headMod ho hbcd) (headMod ho hcde)
    intro i hi
    cases i with
    | zero =>
      rw [ax, by', cz, du, ev]
      exact ⟨h₁,h₂,h₃⟩
    | succ j =>
      exact ih (goodTail ha) (goodTail hb) (goodTail hc) (goodTail hd) (goodTail he)
        (removeHead hq habc h₁) (removeHead hq hbcd h₂) (removeHead hq hcde h₃) j (by omega)

theorem GoodDigits.bounds {Q : Int} (hq : 1 < Q) {n : Nat} {a : Nat → Int}
    (ha : GoodDigits Q n a) (i : Nat) (hi : i < n) :
    0 ≤ a i ∧ a i < Q := by
  obtain ⟨x, _, hx⟩ := ha i hi
  rw [hx]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- Numerals agree only if every one of their stored digits agrees. -/
theorem digitSum_inj {Q : Int} (hq : 1 < Q) {n : Nat} {a b : Nat → Int}
    (ha : GoodDigits Q n a) (hb : GoodDigits Q n b)
    (h : digitSum Q n a = digitSum Q n b) :
    ∀ i, i < n → a i = b i := by
  induction n generalizing a b with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨al, au⟩ := ha.bounds hq 0 (by omega)
    obtain ⟨bl, bu⟩ := hb.bounds hq 0 (by omega)
    simp only [digitSum] at h
    have h0 := congrArg (fun x : Int => x % Q) h
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt al au, Int.emod_eq_of_lt bl bu] at h0
    intro i hi
    cases i with
    | zero => exact h0
    | succ j =>
      apply ih (goodTail ha) (goodTail hb) _ j (by omega)
      apply Int.eq_of_mul_eq_mul_left (show Q ≠ 0 by omega)
      omega

theorem digitSum_bounds {Q : Int} (hq : 1 < Q) {n : Nat} {a : Nat → Int}
    (ha : GoodDigits Q n a) : 0 ≤ digitSum Q n a ∧ digitSum Q n a < Q^n := by
  induction n generalizing a with
  | zero => simp [digitSum]
  | succ n ih =>
    obtain ⟨al, au⟩ := ha.bounds hq 0 (by omega)
    obtain ⟨tl, tu⟩ := ih (goodTail ha)
    have low := Int.mul_nonneg (show 0 ≤ Q by omega) tl
    have high := Int.mul_le_mul_of_nonneg_left
      (show digitSum Q n (fun i => a (i+1)) + 1 ≤ Q^n by omega) (show 0 ≤ Q by omega)
    rw [Int.mul_add, Int.mul_one] at high
    rw [digitSum, Int.pow_succ, Int.mul_comm (Q^n)]
    omega

/-- A parametrization of both intervals in base 12t+1 by indices 0 through 7t. -/
def bandPoint (t j : Int) : Int := if j ≤ 4*t then j else j + 2*t

def bandDigit (t j : Int) : Int := doubled (12*t+1) (bandPoint t j)

theorem bandPoint_mem {t j : Int} (_ht : 0 < t) (hl : 0 ≤ j) (hu : j ≤ 7*t) :
    InBand (12*t+1) (bandPoint t j) := by
  unfold InBand bandPoint
  split <;> omega

theorem bandDigit_eq {t j : Int} (_ht : 0 < t) (hl : 0 ≤ j) (hu : j ≤ 7*t) :
    bandDigit t j = if j ≤ 4*t then 2*j else 2*j - 8*t - 1 := by
  unfold bandDigit doubled bandPoint
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem bandDigit_inj {t i j : Int} (ht : 0 < t)
    (il : 0 ≤ i) (iu : i ≤ 7*t) (jl : 0 ≤ j) (ju : j ≤ 7*t)
    (h : bandDigit t i = bandDigit t j) : i = j := by
  rw [bandDigit_eq ht il iu, bandDigit_eq ht jl ju] at h
  split at h <;> split at h <;> omega

theorem bandDigits_good {t : Int} (ht : 0 < t) {n : Nat} {f : Nat → Int}
    (hf : ∀ i, i < n → 0 ≤ f i ∧ f i ≤ 7*t) :
    GoodDigits (12*t+1) n (fun i => bandDigit t (f i)) :=
  fun i hi => ⟨_, bandPoint_mem ht (hf i hi).1 (hf i hi).2, rfl⟩

/-- Zero extension of a word from an explicit alphabet of size 7t+1. -/
def wordIndex {t n : Nat} (w : Fin n → Fin (7*t+1)) (i : Nat) : Int :=
  if hi : i < n then ((w ⟨i,hi⟩).val : Int) else 0

theorem wordIndex_bounds {t n : Nat} (w : Fin n → Fin (7*t+1)) (i : Nat) (hi : i < n) :
    0 ≤ wordIndex w i ∧ wordIndex w i ≤ 7*(t : Int) := by
  have hw := (w ⟨i,hi⟩).isLt
  rw [wordIndex, dite_eq_left hi]
  omega

def wordDigits {t n : Nat} (w : Fin n → Fin (7*t+1)) (i : Nat) : Int :=
  bandDigit (t : Int) (wordIndex w i)

theorem wordDigits_good {t n : Nat} (ht : 0 < t) (w : Fin n → Fin (7*t+1)) :
    GoodDigits (12*(t : Int)+1) n (wordDigits w) :=
  bandDigits_good (by omega) (wordIndex_bounds w)

/-- A numeral map with an explicit finite domain of cardinality (7t+1)^n. -/
def wordValue {t n : Nat} (w : Fin n → Fin (7*t+1)) : Int :=
  digitSum (12*(t : Int)+1) n (wordDigits w)

theorem wordValue_bounds {t n : Nat} (ht : 0 < t) (w : Fin n → Fin (7*t+1)) :
    0 ≤ wordValue w ∧ wordValue w < (12*(t : Int)+1)^n :=
  digitSum_bounds (by omega) (wordDigits_good ht w)

theorem wordValue_inj {t n : Nat} (ht : 0 < t) {u v : Fin n → Fin (7*t+1)}
    (h : wordValue u = wordValue v) : u = v := by
  funext i
  have hd := digitSum_inj (by omega) (wordDigits_good ht u) (wordDigits_good ht v) h i.val i.isLt
  obtain ⟨ul, uu⟩ := wordIndex_bounds u i.val i.isLt
  obtain ⟨vl, vu⟩ := wordIndex_bounds v i.val i.isLt
  have he := bandDigit_inj (by omega) ul uu vl vu hd
  simp only [wordIndex, dite_eq_left i.isLt] at he
  change ((u i).val : Int) = ((v i).val : Int) at he
  apply Fin.ext
  omega

#print axioms wordValue_inj
#print axioms wordValue_bounds
#print axioms digitAP
#print axioms digitSum_inj
#print axioms digitSum_bounds
#print axioms bandDigit_inj
#print axioms bandDigits_good

end P11
