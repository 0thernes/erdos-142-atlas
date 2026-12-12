-- SPDX-License-Identifier: Apache-2.0
import PeriodTransfer

/-! Exact attainment for periodic words, with unrelated periods allowed. -/
set_option autoImplicit false
namespace PeriodTransfer

variable {T k D E r : Nat} {A : Word}

/-- An interval upper bound together with a periodic word attaining it in mean.
Neither optimality nor positivity of the mass is a hypothesis. -/
def ExactCutoff (k D : Nat) : Prop :=
  ∃ (A : Word) (T r : Nat), 0 < T ∧ Binary A ∧ Period T A ∧ Avoid k D A ∧
    (∀ P, Binary P → Free k (2*D+1) P → total P (2*D+1) ≤ r) ∧
    (2*D+1)*total A T = T*r

theorem period_multiple (hp : Period T A) (m : Nat) : Period (m*T) A := by
  intro i
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]

theorem mass_multiple (hp : Period T A) (m : Nat) : total A (m*T) = m*total A T := by
  have eq : win A T = fun _ => total A T := funext (sum_shift hp)
  have h := sum_win (period_multiple hp m) T
  rw [eq, sum_const, Nat.mul_comm m T, Nat.mul_assoc] at h
  by_cases hT : T = 0
  · simp [hT, total]
  · rw [Nat.mul_comm T m] at h
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hT) h).symm

theorem exact_multiple (hp : Period T A) (h : (2*D+1)*total A T = T*r) (m : Nat) :
    (2*D+1)*total A (m*T) = (m*T)*r := by
  rw [mass_multiple hp, Nat.mul_left_comm, h, Nat.mul_assoc]

/-- Every periodic competitor is dominated, by averaging the interval bound. -/
theorem exact_max (hk : 3 ≤ k)
    (hr : ∀ P, Binary P → Free k (2*D+1) P → total P (2*D+1) ≤ r)
    (he : (2*D+1)*total A T = T*r)
    (P : Word) (n : Nat) (_hn : 0 < n)
    (hb : Binary P) (hp : Period n P) (ha : Avoid k D P) :
    T*total P n ≤ n*total A T := by
  have hw := sum_le (B := fun _ => r) (win_bound hk (Nat.le_refl _) ha hb hr) n
  rw [sum_win hp, sum_const] at hw
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D+1 by omega)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2*D+1) n, he, Nat.mul_left_comm n]
  exact Nat.mul_le_mul_left T hw

/-- A word supported on multiples of D+1 gives strictly positive density. -/
theorem maximum_positive (hk : 3 ≤ k) (hT : 0 < T)
    (hmax : ∀ P n, 0 < n → Binary P → Period n P → Avoid k D P →
      T*total P n ≤ n*total A T) : 0 < total A T := by
  let B : Word := fun i => if i % (D+1) = 0 then 1 else 0
  have hb : Binary B := by intro i; unfold B; split <;> omega
  have hp : Period (D+1) B := by intro i; simp [B]
  have ha : Avoid k D B := by
    intro a d hd hD hall
    have h₀ := hall 0 (by omega)
    have h₁ := hall 1 (by omega)
    simp [B] at h₀ h₁
    rw [Nat.add_mod, h₀, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h₁
    omega
  have pos (n : Nat) : 0 < total B (n+1) := by
    induction n with
    | zero => simp [total, B]
    | succ n ih => rw [total]; omega
  have h := hmax B (D+1) (by omega) hb hp ha
  have p := Nat.mul_pos hT (pos D)
  by_cases ht : total A T = 0
  · rw [ht, Nat.mul_zero] at h
    omega
  · omega

/-- With zero deficit, the same word is admissible and optimal for every
cutoff from D through 2D. The witness retains its original period. -/
theorem exact_plateau (hk : 3 ≤ k) (hT : 0 < T)
    (hb : Binary A) (hp : Period T A) (ha : Avoid k D A)
    (hr : ∀ P, Binary P → Free k (2*D+1) P → total P (2*D+1) ≤ r)
    (he : (2*D+1)*total A T = T*r)
    (hlo : D ≤ E) (hhi : E ≤ 2*D) :
    Avoid k E A ∧ (∀ P n, 0 < n → Binary P → Period n P → Avoid k E P →
      T*total P n ≤ n*total A T) := by
  let t := 2*D+1
  have ht : 0 < t := by unfold t; omega
  have pt : Period t A := rigid hT hp (win_bound hk (Nat.le_refl _) ha hb hr) he
  have fixed (q : Nat) : core A t q = A := by
    induction q with
    | zero => rfl
    | succ q ih => funext i; simp [core, ih, pt i]
  have hc : Cyclic k t A := by
    have h := core_cyclic ht (Nat.le_refl _) ha hb 0
    rw [fixed] at h
    have sh : shift A 0 = A := by funext i; simp [shift]
    rwa [sh] at h
  have reduce (j : Nat) : A (j % t) = A j := by
    have h := period_multiple pt (j/t) (j%t)
    rw [Nat.mul_comm (j/t) t, Nat.mod_add_div] at h
    exact h.symm
  constructor
  · intro a d hd hE hall
    apply hc a d hd (by unfold t; omega)
    intro j hj
    rw [reduce]
    exact hall j hj
  · intro P n hn hbin hper hav
    apply exact_max hk hr he P n hn hbin hper
    exact fun a d hd hD => hav a d hd (Nat.le_trans hD hlo)

/-- Distinct exact cutoffs are strictly more than a factor of two apart. -/
theorem exact_spacing (hk : 3 ≤ k) (hd : D < E)
    (hD : ExactCutoff k D) (hE : ExactCutoff k E) : 2*D < E := by
  obtain ⟨A,T,r,hT,hb,hp,ha,hr,ea⟩ := hD
  obtain ⟨B,U,s,hU,hb',hp',ha',hs,eb⟩ := hE
  have hpA := period_multiple hp U
  have ea' := exact_multiple hp ea U
  rw [Nat.mul_comm U T] at hpA ea'
  have eb' := exact_multiple hp' eb T
  have best := exact_max hk hs eb'
  have hTU := Nat.mul_pos hT hU
  have pos := maximum_positive hk hTU best
  apply Nat.lt_of_not_ge
  intro le
  have impossible := two_scale (a := 0) (b := 0) hk hTU hd le
    ha hb hpA ha' hb' (period_multiple hp' T) hr hs best
    (by rw [Nat.zero_add]; exact ea') (by rw [Nat.zero_add]; exact eb')
  simp only [Nat.mul_zero, Nat.add_zero] at impossible
  omega

#print axioms exact_max
#print axioms maximum_positive
#print axioms exact_plateau
#print axioms exact_spacing
end PeriodTransfer
