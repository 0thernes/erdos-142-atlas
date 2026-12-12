/-!
Finite transfer between moving windows, cyclic capacities and cutoff densities.
Standalone Lean 4.35.0, using only Init. All words are indexed from zero.
The cyclic condition excludes every nonzero residue step, including short orbits.
-/
set_option autoImplicit false
namespace PeriodTransfer

abbrev Word := Nat → Nat
def Binary (A : Word) := ∀ x, A x ≤ 1
def Period (T : Nat) (A : Word) := ∀ x, A (x + T) = A x
def Avoid (k D : Nat) (A : Word) :=
  ∀ a d : Nat, 0 < d → d ≤ D → (∀ i < k, A (a + i*d) = 1) → False
def Free (k t : Nat) (A : Word) :=
  ∀ a d : Nat, 0 < d → a + (k-1)*d < t → (∀ i < k, A (a + i*d) = 1) → False
def Cyclic (k t : Nat) (A : Word) :=
  ∀ a d : Nat, 0 < d → d < t → (∀ i < k, A ((a + i*d) % t) = 1) → False

def total (A : Word) : Nat → Nat
  | 0 => 0
  | n+1 => total A n + A n
def shift (A : Word) (a : Nat) : Word := fun i => A (a+i)
def win (A : Word) (t : Nat) : Word := fun a => total (shift A a) t
def core (A : Word) (t : Nat) : Nat → Word
  | 0 => A
  | q+1 => fun a => min (A a) (core A t q (a+t))

variable {A : Word} {t T k D r c : Nat}

theorem slide (A : Word) (t i : Nat) :
    win A t (i+1) + A i = win A t i + A (i+t) := by
  induction t with
  | zero => simp [win, total]
  | succ t ih =>
    have aux (j : Nat) : win A (t+1) j = win A t j + A (j+t) := rfl
    rw [aux, aux, show i+1+t=i+(t+1) by omega]
    omega

theorem sum_shift (hp : Period T A) (i : Nat) :
    total (shift A i) T = total A T := by
  change win A T i = _
  induction i with
  | zero =>
    have h : shift A 0 = A := by funext i; simp [shift]
    unfold win
    rw [h]
  | succ i ih =>
    have e := slide A T i
    rw [hp i] at e
    omega

theorem sum_plus (A B : Word) (n : Nat) :
    total (fun i => A i + B i) n = total A n + total B n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem sum_const (r n : Nat) : total (fun _ => r) n = n*r := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem sum_le {A B : Word} (h : ∀ i, A i ≤ B i) (n : Nat) :
    total A n ≤ total B n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

theorem sum_win (hp : Period T A) (t : Nat) :
    total (win A t) T = t * total A T := by
  induction t with
  | zero =>
    change total (fun _ => 0) T = _
    rw [sum_const, Nat.mul_zero, Nat.zero_mul]
  | succ t ih =>
    have e : win A (t+1) = fun i => win A t i + shift A t i := by
      funext i
      change win A t i + A (i+t) = win A t i + A (t+i)
      rw [Nat.add_comm i]
    rw [e, sum_plus, ih, sum_shift hp, Nat.succ_mul]

theorem win_bound (hk : 3 ≤ k) (ht : t ≤ 2*D+1) (ha : Avoid k D A)
    (hb : Binary A) (hr : ∀ B, Binary B → Free k t B → total B t ≤ r) :
    ∀ i, win A t i ≤ r := by
  intro i
  apply hr (shift A i) (fun j => hb (i+j))
  intro a d hd hend hall
  have h2 := Nat.mul_le_mul_right d (show 2 ≤ k-1 by omega)
  apply ha (i+a) d hd (by omega)
  intro j hj
  rw [Nat.add_assoc]
  exact hall j hj

theorem core_le (A : Word) (t q i : Nat) : core A t q i ≤ A i := by
  cases q with
  | zero => exact Nat.le_refl _
  | succ q => exact Nat.min_le_left _ _

theorem core_period (hp : Period T A) (t q : Nat) : Period T (core A t q) := by
  induction q with
  | zero => exact hp
  | succ q ih =>
    intro i
    simp only [core, hp i, show i+T+t = i+t+T by omega, ih (i+t)]

theorem core_bit (hb : Binary A) (q i j : Nat) (hj : j ≤ q)
    (h : core A t q i = 1) : A (i+t*j) = 1 := by
  induction q generalizing i j with
  | zero =>
    have : j = 0 := by omega
    simpa [this, core] using h
  | succ q ih =>
    have ha := hb i
    have hh := Nat.le_trans (core_le A t q (i+t)) (hb (i+t))
    simp only [core] at h
    cases j with
    | zero => simp; omega
    | succ j =>
      rw [Nat.mul_succ, show i+(t*j+t)=i+t+t*j by omega]
      exact ih (i+t) j (by omega) (by omega)

/-- A successive intersection pays the original window deficit at most once. -/
theorem core_mass (hp : Period T A) (hb : Binary A)
    (hw : ∀ i, win A t i ≤ r) (q : Nat) :
    total A T + q*(t*total A T) ≤ q*(T*r) + total (core A t q) T := by
  induction q with
  | zero => simp [core]
  | succ q ih =>
    have p (i : Nat) :
        win A t i + shift (core A t q) t i ≤ r + core A t (q+1) i := by
      have h := slide A t i
      have h₀ := hw i
      have h₁ := hw (i+1)
      have h₂ := hb i
      have h₃ := core_le A t q (i+t)
      have h₄ := hb (i+t)
      simp only [core, shift, Nat.add_comm t i]
      omega
    have h := sum_le (A := fun i => win A t i + shift (core A t q) t i)
      (B := fun i => r + core A t (q+1) i) p T
    rw [sum_plus, sum_plus, sum_win hp, sum_shift (core_period hp t q), sum_const] at h
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- A cyclic progression can always be read in the shorter direction. -/
theorem reflect_step {B : Word} (ht : 0 < t)
    (h : ∀ a d, a < t → 0 < d → 2*d ≤ t →
      (∀ i < k, B ((a+i*d)%t) = 1) → False) : Cyclic k t B := by
  intro a d hd hdt hall
  by_cases hshort : 2*d ≤ t
  · apply h (a%t) d (Nat.mod_lt a ht) hd hshort
    intro i hi
    rw [Nat.mod_add_mod]
    exact hall i hi
  · apply h ((a+(k-1)*d)%t) (t-d) (Nat.mod_lt _ ht) (by omega) (by omega)
    intro i hi
    have he : a+(k-1)*d+i*(t-d) = a+(k-1-i)*d + i*t := by
      have h1 := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
      have h2 := Nat.mul_le_mul_left i (show d ≤ t by omega)
      rw [Nat.mul_sub, Nat.sub_mul (k-1) i d]
      omega
    rw [Nat.mod_add_mod, he, Nat.add_mul_mod_self_right]
    exact hall _ (by omega)

/-- Every t-block of the intersection defines an all-step cyclic support. -/
theorem core_cyclic (ht : 0 < t) (hlim : t ≤ 2*D+1)
    (ha : Avoid k D A) (hb : Binary A) (s : Nat) :
    Cyclic k t (shift (core A t (k/2)) s) := by
  apply reflect_step ht
  intro a d hat hd hdt hall
  apply ha (s+a) d hd (by omega)
  intro i hi
  have htiny : (a+i*d)/t ≤ k/2 := by
    have h1 := Nat.mul_le_mul_left i hdt
    rw [Nat.mul_left_comm] at h1
    have h2 := Nat.mul_le_mul_right t (show i ≤ 2*(k/2) by omega)
    rw [Nat.mul_assoc] at h2
    have h3 : (a+i*d)/t < k/2+1 := by
      rw [Nat.div_lt_iff_lt_mul ht, Nat.succ_mul]
      omega
    omega
  have h := core_bit hb (k/2) (s+(a+i*d)%t) _ htiny (hall i hi)
  rw [Nat.add_assoc, Nat.mod_add_div, ← Nat.add_assoc] at h
  exact h

/-- Finite transfer. The average density of the word is (total A T)/T.
r and c may be any valid interval and cyclic upper bounds at length t. -/
theorem transfer (hk : 3 ≤ k) (ht : 0 < t) (hlim : t ≤ 2*D+1)
    (ha : Avoid k D A) (hb : Binary A) (hp : Period T A)
    (hr : ∀ B, Binary B → Free k t B → total B t ≤ r)
    (hc : ∀ B, Binary B → Cyclic k t B → total B t ≤ c) :
    t*(total A T + (k/2)*(t*total A T)) ≤ t*((k/2)*(T*r)) + T*c := by
  have h := core_mass hp hb (win_bound hk hlim ha hb hr) (k/2)
  have p (i : Nat) : win (core A t (k/2)) t i ≤ c := by
    apply hc _ _ (core_cyclic ht hlim ha hb i)
    exact fun j => Nat.le_trans (core_le A t (k/2) (i+j)) (hb _)
  have hsum := sum_le (A := win (core A t (k/2)) t) (B := fun _ => c) p T
  rw [sum_win (core_period hp t _), sum_const] at hsum
  have hh := Nat.mul_le_mul_left t h
  rw [Nat.mul_add t ((k/2)*(T*r))] at hh
  omega

theorem win_period (hp : Period T A) (n : Nat) : Period T (win A n) := by
  intro i
  unfold win
  have e : shift A (i+T) = shift A i := by
    funext j
    simp only [shift, show i+T+j = i+j+T by omega, hp (i+j)]
  rw [e]

theorem interval_windows {n : Nat} (hn : n ≤ (k-1)*D+1)
    (hk : 3 ≤ k) (ha : Avoid k D A) (hb : Binary A)
    (hr : ∀ B, Binary B → Free k n B → total B n ≤ r) :
    ∀ i, win A n i ≤ r := by
  intro i
  apply hr (shift A i) (fun j => hb (i+j))
  intro a d hd hend hall
  have hlt : d ≤ D := by
    apply Nat.le_of_not_lt
    intro h
    have hh := Nat.mul_lt_mul_of_pos_left (show D < d by omega)
      (show 0 < k-1 by omega)
    omega
  apply ha (i+a) d hd hlt
  intro j hj
  rw [Nat.add_assoc]
  exact hall j hj

/-- An equality case forces every window to have the same count. -/
theorem rigid (hT : 0 < T) (hp : Period T A) (hw : ∀ i, win A t i ≤ r)
    (heq : t*total A T = T*r) : Period t A := by
  have eqw (i : Nat) : win A t i = r := by
    have h := sum_shift (win_period hp t) i
    rw [sum_win hp, heq] at h
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
    rw [hm, Nat.succ_mul] at h
    have hslide := slide (win A t) m i
    have hsmall := sum_le (A := shift (win A t) (i+1)) (B := fun _ => r)
      (fun j => hw (i+1+j)) m
    rw [sum_const] at hsmall
    change win (win A t) m (i+1) ≤ m*r at hsmall
    change win (win A t) m i + win A t (i+m) = m*r+r at h
    have htop := hw i
    omega
  intro i
  have h := slide A t i
  rw [eqw (i+1), eqw i] at h
  omega

theorem no_core {d : Nat} (ha : Avoid k D A) (hb : Binary A)
    (hd : 0 < d) (hD : d ≤ D) : core A d (k-1) = fun _ => 0 := by
  funext i
  have hh := Nat.le_trans (core_le A d (k-1) i) (hb i)
  by_cases h : core A d (k-1) i = 1
  · exfalso
    apply ha i d hd hD
    intro j hj
    rw [Nat.mul_comm]
    exact core_bit hb (k-1) i j (by omega) h
  · omega

/-- When two window lengths differ by d, their deficits jointly pay for
one further intersection with a translate at distance d. -/
theorem paired_mass {d s : Nat} (hp : Period T A)
    (ht : ∀ i, win A t i ≤ r) (hu : ∀ i, win A (t+d) i ≤ s) (q : Nat) :
    total A T + q*((t+(t+d))*total A T) ≤ q*(T*(r+s)) + total (core A d q) T := by
  induction q with
  | zero => simp [core]
  | succ q ih =>
    have hpt (i : Nat) :
        shift (win A t) 1 i + win A (t+d) i + shift (core A d q) (t+d) i ≤
        (r+s) + shift (core A d (q+1)) t i := by
      have h₁ := slide A t i
      have h₂ := slide A (t+d) i
      have h₃ := ht i
      have h₄ := ht (i+1)
      have h₅ := hu i
      have h₆ := hu (i+1)
      have h₇ := core_le A d q (i+(t+d))
      simp only [core, shift, Nat.add_comm 1 i, Nat.add_comm (t+d) i,
        Nat.add_comm t i, Nat.add_assoc i t d]
      omega
    have hh := sum_le
      (A := fun i => shift (win A t) 1 i + win A (t+d) i + shift (core A d q) (t+d) i)
      (B := fun i => r+s + shift (core A d (q+1)) t i) hpt T
    rw [sum_plus, sum_plus, sum_plus, sum_shift (win_period hp t),
      sum_win hp, sum_win hp, sum_shift (core_period hp d q),
      sum_shift (core_period hp d (q+1)), sum_const] at hh
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_mul t (t+d)]
    rw [Nat.add_mul t (t+d)] at ih
    omega

/-- Two nearby lengths cannot both have very small deficits. -/
theorem separation {d s : Nat} (hk : 3 ≤ k) (hd : 0 < d) (hD : d ≤ D)
    (hlim : t+d ≤ (k-1)*D+1)
    (ha : Avoid k D A) (hb : Binary A) (hp : Period T A)
    (hr : ∀ B, Binary B → Free k t B → total B t ≤ r)
    (hs : ∀ B, Binary B → Free k (t+d) B → total B (t+d) ≤ s) :
    total A T + (k-1)*((t+(t+d))*total A T) ≤ (k-1)*(T*(r+s)) := by
  have h := paired_mass hp (interval_windows (by omega) hk ha hb hr)
    (interval_windows hlim hk ha hb hs) (k-1)
  rw [no_core ha hb hd hD, sum_const, Nat.mul_zero, Nat.add_zero] at h
  exact h

def repeatWord (B : Word) (t : Nat) : Word := fun i => B (i%t)

theorem promote {B : Word} (ht : 0 < t) (h : Cyclic k t B) (hb : Binary B) :
    Binary (repeatWord B t) ∧ Period t (repeatWord B t) ∧
    Avoid k (t-1) (repeatWord B t) ∧ total (repeatWord B t) t = total B t := by
  refine ⟨fun i => hb _, ?_, ?_, ?_⟩
  · intro i
    simp [repeatWord]
  · intro a d hd hd' hall
    exact h a d hd (by omega) hall
  · suffices aux : ∀ n ≤ t, total (repeatWord B t) n = total B n from aux t (Nat.le_refl _)
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total, total, ih (by omega)]
      simp [repeatWord, Nat.mod_eq_of_lt (show n < t by omega)]

theorem sum_scale (A : Word) (n b : Nat) :
    total (fun i => b*A i) n = b*total A n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Nat.mul_add]

/-- If the density of B dominates every periodic competitor at cutoff E,
then it dominates the cyclic extraction from A at any length t>E. -/
theorem dominate {E : Nat} {B : Word} (hT : 0 < T) (hE : E < t)
    (hlim : t ≤ 2*D+1) (ha : Avoid k D A) (hb : Binary A) (hp : Period T A)
    (hmax : ∀ P n, 0 < n → Binary P → Period n P → Avoid k E P →
      T*total P n ≤ n*total B T) :
    total (core A t (k/2)) T ≤ total B T := by
  have ht : 0 < t := by omega
  have aux (i : Nat) : T * win (core A t (k/2)) t i ≤ t*total B T := by
    have h := core_cyclic ht hlim ha hb i
    have hbin : Binary (shift (core A t (k/2)) i) :=
      fun j => Nat.le_trans (core_le A t (k/2) (i+j)) (hb _)
    obtain ⟨hb', hp', ha', heq⟩ := promote ht h hbin
    have hh := hmax _ t ht hb' hp'
      (fun a d h1 h2 => ha' a d h1 (by omega))
    rw [heq] at hh
    exact hh
  have z := sum_le (A := fun i => T*win (core A t (k/2)) t i)
    (B := fun _ => t*total B T) aux T
  rw [sum_scale, sum_win (core_period hp t _), sum_const] at z
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left z hT) ht

/-- The two-scale inequality at t=2D+1 and u=2E+1, D<E≤2D.
The variables a,b are the window deficits multiplied by the common period.
No optimality assumption is necessary for the first word A. -/
theorem two_scale {E s a b : Nat} {B : Word}
    (hk : 3 ≤ k) (hT : 0 < T) (hDE : D < E) (hE : E ≤ 2*D)
    (ha : Avoid k D A) (hb : Binary A) (hp : Period T A)
    (ha' : Avoid k E B) (hb' : Binary B) (hp' : Period T B)
    (hr : ∀ P, Binary P → Free k (2*D+1) P → total P (2*D+1) ≤ r)
    (hs : ∀ P, Binary P → Free k (2*E+1) P → total P (2*E+1) ≤ s)
    (hmax : ∀ P n, 0 < n → Binary P → Period n P → Avoid k E P →
      T*total P n ≤ n*total B T)
    (heqa : a + (2*D+1)*total A T = T*r)
    (heqb : b + (2*E+1)*total B T = T*s) :
    total B T ≤ (k-1)*((1+(k/2)*(2*D+1))*a+b) := by
  let t := 2*D+1
  let u := 2*E+1
  have hcore := dominate (t := 2*D+1) hT (by omega) (Nat.le_refl _) ha hb hp hmax
  have hmass := core_mass hp hb (win_bound hk (Nat.le_refl _) ha hb hr) (k/2)
  rw [← heqa, Nat.mul_add] at hmass
  have hXY : total A T ≤ (k/2)*a + total B T := by omega
  have hstep := Nat.mul_le_mul_left t hXY
  rw [Nat.mul_add, ← Nat.mul_assoc t, Nat.mul_comm t (k/2)] at hstep
  have he : t+(u-t)=u := by unfold t u; omega
  have hs' : ∀ P, Binary P → Free k (t+(u-t)) P → total P (t+(u-t)) ≤ s := by
    rw [he]
    exact hs
  have hlow := Nat.mul_le_mul_right E (show 2 ≤ k-1 by omega)
  have hsep := separation (t := t) (d := u-t) hk (by unfold t u; omega)
    (by unfold t u; omega) (by unfold t u; omega) ha' hb' hp' hr hs'
  rw [he] at hsep
  have hbound : T*(r+s) ≤ (t+u)*total B T + ((1+(k/2)*t)*a+b) := by
    change a + t*total A T = T*r at heqa
    change b + u*total B T = T*s at heqb
    rw [Nat.mul_add, Nat.add_mul t u, Nat.add_mul 1, Nat.one_mul]
    omega
  have hfinal := Nat.mul_le_mul_left (k-1) hbound
  rw [Nat.mul_add (k-1)] at hfinal
  change total B T ≤ (k-1)*((1+(k/2)*t)*a+b)
  omega

#print axioms core_cyclic
#print axioms transfer
#print axioms rigid
#print axioms separation
#print axioms promote
#print axioms two_scale
end PeriodTransfer
