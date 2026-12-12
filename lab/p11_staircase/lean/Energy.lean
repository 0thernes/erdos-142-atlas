import Std

/-! Polynomial identities needed for the inner and outer digit layers.
All digit vectors are restricted to their first n coordinates. -/
namespace P11

def energy : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => energy n f + f n * f n

def Quad (a b c d e : Int) : Prop :=
  a - 3*b + 3*c - d = 0 ∧ b - 3*c + 3*d - e = 0

def Line (a b c d e : Int) : Prop :=
  a+c = 2*b ∧ b+d = 2*c ∧ c+e = 2*d

theorem lineEnergy {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Line (a i) (b i) (c i) (d i) (e i)) :
    Quad (energy n a) (energy n b) (energy n c) (energy n d) (energy n e) := by
  induction n with
  | zero => simp [Quad, energy]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih fun i hi => h i (by omega)
    obtain ⟨l,m,r⟩ := h n (by omega)
    have hc : c n = 2*b n - a n := by omega
    have hd : d n = 3*b n - 2*a n := by omega
    have he : e n = 4*b n - 3*a n := by omega
    simp only [Quad, energy, hc, hd, he]
    constructor <;> grind

theorem fourthEnergy {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i)) :
    energy n a - 4*energy n b + 6*energy n c - 4*energy n d + energy n e =
    6 * energy n (fun i => a i - 2*b i + c i) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have prev := ih fun i hi => h i (by omega)
    obtain ⟨l,r⟩ := h n (by omega)
    have hd : d n = a n - 3*b n + 3*c n := by omega
    have he : e n = 3*a n - 8*b n + 6*c n := by omega
    simp only [energy, hd, he]
    grind

theorem energyNonneg (n : Nat) (f : Nat → Int) : 0 ≤ energy n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [energy]
    have hs : 0 ≤ f n * f n := by
      rcases Int.le_total (f n) 0 with hf | hf
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hf hf
      · exact Int.mul_nonneg hf hf
    omega

theorem energyZero {n : Nat} {f : Nat → Int} (h : energy n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    simp only [energy] at h
    have hp := energyNonneg n f
    have hs : 0 ≤ f n * f n := by
      rcases Int.le_total (f n) 0 with hf | hf
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hf hf
      · exact Int.mul_nonneg hf hf
    intro i hi
    by_cases hni : i = n
    · subst i
      have hz : f n * f n = 0 := by omega
      exact (Int.mul_eq_zero.mp hz).elim id id
    · exact ih (by omega) i (by omega)

theorem lineConstant {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Line (a i) (b i) (c i) (d i) (e i))
    (hab : energy n a = energy n b) (hbc : energy n b = energy n c) :
    ∀ i, i < n → a i = b i := by
  have formula : energy n a - 2*energy n b + energy n c =
      2*energy n (fun i => a i - b i) := by
    clear hab hbc
    induction n with
    | zero => simp [energy]
    | succ n ih =>
      have prev := ih fun i hi => h i (by omega)
      obtain ⟨l,_,_⟩ := h n (by omega)
      have hc : c n = 2*b n - a n := by omega
      simp only [energy, hc]
      grind
  have hz : energy n (fun i => a i - b i) = 0 := by omega
  intro i hi
  have := energyZero hz i hi
  omega

theorem quadConstant {n : Nat} {a b c d e : Nat → Int}
    (h : ∀ i, i < n → Quad (a i) (b i) (c i) (d i) (e i))
    (hab : energy n a = energy n b) (hbc : energy n b = energy n c)
    (hcd : energy n c = energy n d) (hde : energy n d = energy n e) :
    ∀ i, i < n → a i = b i := by
  have formula := fourthEnergy h
  have hz : energy n (fun i => a i - 2*b i + c i) = 0 := by omega
  apply lineConstant (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) _ hab hbc
  intro i hi
  obtain ⟨l,r⟩ := h i hi
  have := energyZero hz i hi
  unfold Line
  omega

#print axioms quadConstant
#print axioms lineEnergy
end P11
