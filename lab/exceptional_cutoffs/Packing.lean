/- Finite one-sided interval packing. Scale all rational costs by a common
   denominator. No imports beyond Lean's implicit Init. -/
namespace CutoffPacking

def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => partialSum f n + f n

theorem partialSum_mono (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    partialSum f a ≤ partialSum f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    rw [partialSum]
    by_cases h : a = b + 1
    · rw [h, partialSum]; exact Nat.le_refl _
    · have := ih (by omega)
      omega

def mass (f : Nat → Nat) (a b : Nat) := partialSum f b - partialSum f a

theorem add_mass (f : Nat → Nat) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    mass f a c = mass f a b + mass f b c := by
  have := partialSum_mono f ab
  have := partialSum_mono f bc
  unfold mass
  omega

theorem mass_step (f : Nat → Nat) {a b : Nat} (ab : a ≤ b) :
    mass f a (b+1) = mass f a b + f b := by
  have := partialSum_mono f ab
  unfold mass
  rw [partialSum]
  omega

theorem compare (f g : Nat → Nat) {a b : Nat} (ab : a ≤ b) (c : Nat)
    (bound : ∀ i, a ≤ i → i < b → f i ≤ g i + c) :
    mass f a b ≤ mass g a b + (b-a)*c := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a; simp [mass]
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; simp [mass]
    have h : a ≤ b := by omega
    have p := ih h (fun i hi lt => bound i hi (by omega))
    have q := bound b h (by omega)
    rw [mass_step f h, mass_step g h, show b+1-a=b-a+1 by omega, Nat.add_mul,
      Nat.one_mul]
    omega

theorem minimal {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := h
      exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun lt => h ⟨m,lt,hm⟩)⟩

variable (u w h B : Nat → Nat)

def charge (a i : Nat) (w h : Nat → Nat) : Nat :=
  if a + h i ≤ i+1 then w i else 0

theorem dec (geo : ∀ n, u (n+1) + u (n+1) ≤ u n)
    {m n : Nat} (mn : m ≤ n) : u n ≤ u m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    have := geo n
    omega

theorem tail (f g : Nat → Nat) (s r b : Nat) (sb : s ≤ b)
    (geo : ∀ n, u (n+1) + u (n+1) ≤ u n)
    (bound : ∀ i, s ≤ i → i < b → f i ≤ g i + u (r+(i-s)+1)) :
    mass f s b + u (r+(b-s)) ≤ mass g s b + u r := by
  induction b with
  | zero =>
    have : s = 0 := by omega
    subst s; simp [mass]
  | succ b ih =>
    by_cases e : s = b+1
    · subst s; simp [mass]
    have sb' : s ≤ b := by omega
    have := ih sb' (fun i hi lt => bound i hi (by omega))
    have := bound b sb' (by omega)
    have := geo (r+(b-s))
    rw [mass_step f sb', mass_step g sb', show r+(b+1-s)=r+(b-s)+1 by omega]
    omega

/-- The interval [i+1-h i, i+1) must contain at least u(h i) units of
    variation when w i > 0. Only intervals contained in [a,b) contribute. -/
theorem packing
    (geo : ∀ n, u (n+1) + u (n+1) ≤ u n)
    (pos : ∀ i, 0 < h i)
    (cost : ∀ i, h i * w i ≤ u (h i))
    (mono : ∀ x y, x ≤ y → B x ≤ B y)
    (localBound : ∀ i, 0 < w i → h i ≤ i+1 → B (i+1-h i) + u (h i) ≤ B (i+1))
    (a b : Nat) (ab : a ≤ b) :
    mass (fun i => charge a i w h) a b ≤ 2 * (B b - B a) := by
  generalize en : b-a = n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    let f := fun i => charge a i w h
    let P := fun t => ∃ i, a ≤ i ∧ i < b ∧ 0 < f i ∧ h i = t
    by_cases ex : ∃ t, P t
    · obtain ⟨t, ⟨j, aj, jb, fj, hj⟩, low⟩ := minimal ex
      have tj := pos j
      have fit : a + h j ≤ j+1 := by
        by_cases z : a + h j ≤ j+1
        · exact z
        · simp [f, charge, z] at fj
      have paid := localBound j (by simpa [f, charge, fit] using fj) (by omega)
      let l := j+1-t
      let r := j+1
      have al : a ≤ l := by unfold l; omega
      have lr : l < r := by unfold l r; omega
      have rb : r ≤ b := by unfold r; omega
      have L := ih (l-a) (by omega) a l al rfl
      have R := ih (b-r) (by omega) r b rb rfl
      have small : ∀ i, a ≤ i → i < b → f i ≤ u t / t := by
        intro i ai ib
        by_cases fi : 0 < f i
        · have ht := low (h i) ⟨i,ai,ib,fi,rfl⟩
          have hw : f i ≤ w i := by unfold f charge; split <;> omega
          have q := Nat.le_trans (Nat.mul_le_mul ht hw) (cost i)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < t), Nat.mul_comm]
          exact Nat.le_trans q (dec u geo ht)
        · exact Nat.le_trans (Nat.le_of_not_gt fi) (Nat.zero_le _)
      have mid := compare f (fun _ => 0) (Nat.le_of_lt lr) (u t / t)
        (fun i li ir => by have := small i (by omega) (by omega); omega)
      have null : ∀ m, partialSum (fun _ => 0) m = 0 := by
        intro m; induction m <;> simp [partialSum, *]
      have z : mass (fun _ => 0) l r = 0 := by simp [mass, null]
      rw [z, Nat.zero_add, show r-l=t by unfold l r; omega] at mid
      have cap := Nat.mul_div_le (u t) t
      let g := fun i => charge r i w h
      let s := min b (r+t-1)
      have rs : r ≤ s := by unfold s; omega
      have sb : s ≤ b := by unfold s; omega
      have near := compare f g rs (u t / t)
        (fun i ri is' => by have := small i (by omega) (by omega); omega)
      have nc := Nat.mul_le_mul_right (u t / t) (show s-r ≤ t-1 by unfold s; omega)
      have tpos : 0 < t := by omega
      have spare : (t-1)*(u t / t) + u t / t = t*(u t / t) := by
        rw [← Nat.succ_mul, show (t-1).succ = t by omega]
      have geoDiv : ∀ n, u (n+1)/t + u (n+1)/t ≤ u n/t := by
        intro n
        rw [Nat.le_div_iff_mul_le tpos, Nat.add_mul]
        have z := Nat.div_mul_le_self (u (n+1)) t
        have := geo n
        omega
      have far : mass f s b ≤ mass g s b + u t / t := by
        apply Nat.le_trans (Nat.le_add_right _ (u (t+(b-s))/t))
        apply tail (fun n => u n / t) f g s t b sb geoDiv
        intro i si ib
        by_cases hi : r + h i ≤ i+1
        · have ge : g i = w i := by simp [g, charge, hi]
          have de : f i ≤ w i := by unfold f charge; split <;> omega
          rw [ge]
          exact Nat.le_trans de (Nat.le_add_right _ _)
        · have hbig : t+(i-s)+1 ≤ h i := by unfold s at *; omega
          have q := dec u geo hbig
          have hw : f i ≤ w i := by unfold f charge; split <;> omega
          have p := Nat.mul_le_mul (show t ≤ h i by omega) hw
          apply Nat.le_trans _ (Nat.le_add_left _ (g i))
          rw [Nat.le_div_iff_mul_le tpos, Nat.mul_comm]
          exact Nat.le_trans p (Nat.le_trans (cost i) q)
      change mass f a l ≤ _ at L
      change mass g r b ≤ _ at R
      change mass f a b ≤ _
      rw [add_mass f al (by omega : l ≤ b), add_mass f (Nat.le_of_lt lr) rb,
        add_mass f rs sb]
      rw [add_mass g rs sb] at R
      have := mono a l al
      have := mono r b rb
      rw [hj] at paid
      change B l + u t ≤ B r at paid
      omega
    · have z : mass f a b = 0 := by
        have v := compare f (fun _ => 0) ab 0 (by
          intro i ai ib
          by_cases fi : 0 < f i
          · exact False.elim (ex ⟨h i, i, ai, ib, fi, rfl⟩)
          · omega)
        have null : ∀ m, partialSum (fun _ => 0) m = 0 := by
          intro m; induction m <;> simp [partialSum, *]
        simpa [mass, null] using v
      change mass f a b ≤ _
      rw [z]; omega

#print axioms packing
end CutoffPacking
