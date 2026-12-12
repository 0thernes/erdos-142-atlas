-- SPDX-License-Identifier: Apache-2.0
-- Roadmap 27. No external libraries. The analytic endpoint inequality is an input.
set_option autoImplicit false
namespace AdjacentWindows

/-- A binary sequence represents a subset of [0,n). Only the prefix is used. -/
def count (s : Nat → Nat) (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count s A n + if A (s n) then 1 else 0

def free (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i*d < n ∧ A (a + i*d) = true) → False

theorem best (P : Nat → Prop) (h : P 0) (b : Nat) :
    ∃ x, P x ∧ x ≤ b ∧ ∀ y, P y → y ≤ b → y ≤ x := by
  induction b with
  | zero => exact ⟨0, h, Nat.le_refl _, fun _ _ hy => hy⟩
  | succ b ih =>
    by_cases hx : P (b+1)
    · exact ⟨_, hx, Nat.le_refl _, fun _ _ hy => hy⟩
    · obtain ⟨x, hp, hb, hm⟩ := ih
      refine ⟨x, hp, by omega, fun y py hy => hm y py ?_⟩
      have : y ≠ b+1 := fun eq => hx (eq ▸ py)
      omega

theorem count_le (s : Nat → Nat) (A : Nat → Bool) (n : Nat) : count s A n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [count]; split <;> omega

def optimal (k n x : Nat) : Prop :=
  (∃ A, free k n A ∧ count id A n = x) ∧ ∀ A, free k n A → count id A n ≤ x

theorem attained (k n : Nat) (hk : 0 < k) : ∃ x, optimal k n x := by
  have h0 : ∃ A, free k n A ∧ count id A n = 0 := by
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro a d _ h
      exact Bool.false_ne_true (h 0 hk).2
    · induction n <;> simp_all [count]
  obtain ⟨x, hx, _, hm⟩ := best (fun x => ∃ A, free k n A ∧ count id A n = x) h0 n
  exact ⟨x, hx, fun A hf => hm _ ⟨A, hf, rfl⟩ (count_le id A n)⟩

/-- Totalized at k=0 only. All ratio results below start at length 3. -/
noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (attained k n h) else 0

theorem opt {k : Nat} (hk : 0 < k) (n : Nat) : optimal k n (r k n) := by
  simp only [r, hk, dite_true]
  exact Classical.choose_spec (attained k n hk)

theorem take_free {A : Nat → Bool} {k n x y : Nat} (hf : free k n A) (h : x+y ≤ n) :
    free k y (fun i => A (x+i)) := by
  intro a d hd hp
  apply hf (x+a) d hd
  intro i hi
  obtain ⟨hb, ha⟩ := hp i hi
  exact ⟨by omega, by simpa [Nat.add_assoc] using ha⟩

theorem split_count (A : Nat → Bool) (x y : Nat) :
    count id A (x+y) = count id A x + count id (fun i => A (x+i)) y := by
  induction y with
  | zero => simp [count]
  | succ y ih =>
    let B := fun i => A (x+i)
    change count id A (x+y) + (if A (x+y) then 1 else 0) =
      count id A x + (count id B y + (if A (x+y) then 1 else 0))
    rw [ih, Nat.add_assoc]

theorem positive {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) : 0 < r k n := by
  let A := fun i : Nat => decide (i = 0)
  have hf : free k n A := by
    intro a d hd hp
    have hv := (hp 1 (by omega)).2
    simp [A] at hv
    omega
  have hc := (opt (show 0 < k by omega) n).2 A hf
  have h := split_count A 1 (n-1)
  rw [Nat.add_sub_of_le hn] at h
  have h1 : count id A 1 = 1 := by rfl
  omega

theorem subadd (k x y : Nat) : r k (x+y) ≤ r k x + r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, he⟩ := (opt hk (x+y)).1
    have hl : free k x A := by
      simpa using take_free (x := 0) (y := x) hf (by omega)
    rw [← he, split_count]
    exact Nat.add_le_add ((opt hk x).2 A hl) ((opt hk y).2 _ (take_free hf (Nat.le_refl _)))
  · simp [r, hk]

theorem mono (k x y : Nat) (h : x ≤ y) : r k x ≤ r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, he⟩ := (opt hk x).1
    let B := fun i => if i < x then A i else false
    have hb : free k y B := by
      intro a d hd hp
      apply hf a d hd
      intro i hi
      have hbi := (hp i hi).2
      simp [B] at hbi
      exact hbi
    have same : ∀ t, t ≤ x → count id B t = count id A t := by
      intro t
      induction t with
      | zero => simp [count]
      | succ t ih =>
        intro ht
        rw [count, count, ih (by omega)]
        simp [B, show t < x by omega]
    have hxy := split_count B x (y-x)
    rw [Nat.add_sub_of_le h, same x (Nat.le_refl _), he] at hxy
    have := (opt hk y).2 B hb
    omega
  · simp [r, hk]

/-- Splitting into blocks of length x, including a possibly short final block. -/
theorem blocks (k x y : Nat) (hx : 0 < x) :
    r k y * x ≤ r k x * (y+x) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : y ≤ x
    · exact Nat.mul_le_mul (mono k y x h) (by omega)
    · have hi := ih (y-x) (by omega)
      have he : y-x+x = y := by omega
      rw [he] at hi
      have hb := subadd k (y-x) x
      rw [he] at hb
      exact Nat.le_trans (Nat.mul_le_mul_right x hb) (by
        rw [Nat.add_mul, Nat.mul_add]
        exact Nat.add_le_add_right hi _)

theorem density (k x y : Nat) (hx : 0 < x) (h : x ≤ y) :
    r k y * x ≤ 2 * r k x * y := by
  refine Nat.le_trans (blocks k x y hx) ?_
  calc
    _ ≤ r k x * (2*y) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

/-- If a cell contains a bad length, the endpoint densities are comparable. -/
theorem bad_cell {j x y n D : Nat} (hx : 0 < x) (l : x ≤ n) (u : n ≤ y)
    (bad : r (j+1) n ≤ D * r j n) :
    r (j+1) y * x ≤ (4*D) * r j x * y := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  calc
    _ = r (j+1) y * n * x := by ac_rfl
    _ ≤ 2 * r (j+1) n * y * x := Nat.mul_le_mul_right _ (density _ _ _ (by omega) u)
    _ ≤ 2 * (D * r j n) * y * x :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bad))
    _ = (2*D*y) * (r j n * x) := by ac_rfl
    _ ≤ (2*D*y) * (2*r j x*n) := Nat.mul_le_mul_left _ (density _ _ _ hx l)
    _ = _ := by rw [show 4 = 2*2 from rfl]; ac_rfl

def Good (X : Nat → Nat) (D i : Nat) : Prop :=
  ∀ n, X i ≤ n → n ≤ X (i+1) → D * r (3+i) n ≤ r (3+i+1) n

theorem all_bad (X : Nat → Nat) (D m : Nat) (pos : ∀ i, 0 < X i)
    (bad : ∀ i, i < m → ¬ Good X D i) :
    r (3+m) (X m) * X 0 ≤ (4*D)^m * r 3 (X 0) * X m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i h => bad i (by omega))
    have witness : ∃ n, X m ≤ n ∧ n ≤ X (m+1) ∧ r (3+m+1) n ≤ D * r (3+m) n := by
      apply Classical.byContradiction
      intro h
      apply bad m (by omega)
      intro n l u
      exact Nat.le_of_not_ge (fun hb => h ⟨n,l,u,hb⟩)
    obtain ⟨n,l,u,hb⟩ := witness
    have hc := bad_cell (pos m) l u hb
    apply Nat.le_of_mul_le_mul_right _ (pos m)
    calc
      _ = r (3+m+1) (X (m+1)) * X m * X 0 := by rw [← Nat.add_assoc]; ac_rfl
      _ ≤ (4*D) * r (3+m) (X m) * X (m+1) * X 0 := Nat.mul_le_mul_right _ hc
      _ = (4*D*X (m+1)) * (r (3+m) (X m) * X 0) := by ac_rfl
      _ ≤ (4*D*X (m+1)) * ((4*D)^m * r 3 (X 0) * X m) := Nat.mul_le_mul_left _ hi
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- The actual interval extremum on [0,n). No division or analytic axioms. -/
theorem window (X : Nat → Nat) (D m : Nat) (pos : ∀ i, 0 < X i)
    (inc : ∀ i, i < m → X i ≤ X (i+1))
    (gap : (4*D)^m * r 3 (X 0) * X m < r (3+m) (X m) * X 0) :
    ∃ i, i < m ∧ X i ≤ X (i+1) ∧ Good X D i := by
  apply Classical.byContradiction
  intro h
  exact (Nat.not_le_of_lt gap) (all_bad X D m pos fun i hi p => h ⟨i,hi,inc i hi,p⟩)

/-- A finite union of bounded sets of parameters is bounded. -/
private theorem cutoff (P : Nat → Nat → Prop) (m : Nat)
    (h : ∀ i, i < m → ∃ B, ∀ t ≥ B, ¬ P i t) :
    ∃ B, ∀ t ≥ B, ∀ i, i < m → ¬ P i t := by
  induction m with
  | zero => exact ⟨0, fun _ _ _ hlt => by omega⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨c,hc⟩ := h m (by omega)
    refine ⟨b+c, ?_⟩
    intro t ht i hi
    by_cases he : i = m
    · subst i; exact hc t (by omega)
    · exact hb t (by omega) i (by omega)

/-- One index works for arbitrarily large parameters, given eventual endpoint
separation. The argument does not select the index effectively. -/
theorem fixed_window (X : Nat → Nat → Nat) (D : Nat → Nat) (m B : Nat)
    (pos : ∀ t ≥ B, ∀ i, 0 < X t i)
    (inc : ∀ t ≥ B, ∀ i, i < m → X t i ≤ X t (i+1))
    (gap : ∀ t ≥ B, (4*D t)^m * r 3 (X t 0) * X t m < r (3+m) (X t m) * X t 0) :
    ∃ i, i < m ∧ ∀ b, ∃ t ≥ b, B ≤ t ∧ Good (X t) (D t) i := by
  apply Classical.byContradiction
  intro no
  have bound : ∀ i, i < m → ∃ b, ∀ t ≥ b, ¬ Good (X t) (D t) i := by
    intro i hi
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨i,hi,?_⟩
    intro b
    apply Classical.byContradiction
    intro hbad
    exact h ⟨B+b,fun t ht hg => hbad ⟨t,by omega,by omega,hg⟩⟩
  obtain ⟨b,hb⟩ := cutoff (fun i t => Good (X t) (D t) i) m bound
  have h : B ≤ B+b := by omega
  obtain ⟨i,hi,_,hg⟩ := window _ _ _ (pos _ h) (inc _ h) (gap _ h)
  exact hb (B+b) (by omega) i hi hg

/-- A uniform defect of order L in base two. -/
def Large (L : Nat → Nat) (k : Nat) : Prop :=
  ∃ A, 0 < A ∧ ∃ B, ∀ n ≥ B, 2^(L n / A) * r k n ≤ n

theorem boundary (P : Nat → Prop) (k : Nat) (lo : 3 ≤ k) (start : P 3) (stop : ¬ P k) :
    ∃ j, 3 ≤ j ∧ j < k ∧ P j ∧ ¬ P (j+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk : 3 ≤ k := by
      have : k+1 ≠ 3 := fun he => stop (he.symm ▸ start)
      omega
    by_cases h : P k
    · exact ⟨k,hk,by omega,h,stop⟩
    · obtain ⟨j,hj,hlt,hp,hn⟩ := ih hk h
      exact ⟨j,hj,by omega,hp,hn⟩

theorem transfer {j n y u v w : Nat} (hn : 0 < n) (hy : n ≤ y)
    (num : 2^u * r j n ≤ n) (den : y < 2^v * r (j+1) y)
    (budget : w + v + 1 ≤ u) : 2^w * r j n ≤ r (j+1) n := by
  have hp : 0 < 2^v * 2 * y := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
    (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (2^(w+v+1)*r j n)*y := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    _ ≤ (2^u*r j n)*y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) budget))
    _ ≤ n*y := Nat.mul_le_mul_right _ num
    _ ≤ n*(2^v*r (j+1) y) := Nat.mul_le_mul_left _ (Nat.le_of_lt den)
    _ = 2^v*(r (j+1) y*n) := by ac_rfl
    _ ≤ 2^v*(2*r (j+1) n*y) := Nat.mul_le_mul_left _ (density _ _ _ hn hy)
    _ = _ := by ac_rfl

/-- The same index and rate work on [y^(1/H),y] for every fixed H ≥ 2.
All quantifiers over lengths and parameters are over natural numbers.
For the applications L is the integer part of the specified real scale. -/
theorem power_windows (L : Nat → Nat) (k : Nat) (hk : 3 ≤ k)
    (grow : ∀ a, ∃ B, ∀ n ≥ B, a ≤ L n)
    (scale : ∀ H ≥ 2, ∃ C, 0 < C ∧ ∃ B, ∀ n ≥ B, ∀ y ≤ n^H, L y ≤ L n*C)
    (start : Large L 3) (stop : ¬ Large L k) :
    ∃ j, 3 ≤ j ∧ j < k ∧ ∃ P, 0 < P ∧ ∀ H ≥ 2, ∀ b, ∃ y ≥ b,
      ∀ n, n ≤ y → y ≤ n^H → 2^(L n/P) * r j n ≤ r (j+1) n := by
  obtain ⟨j,hj,hk',⟨A,hA,B,hB⟩,hs⟩ := boundary (Large L) k hk start stop
  refine ⟨j,hj,hk',A*4,by omega,?_⟩
  intro H hH b
  obtain ⟨C,hC,M,hM⟩ := scale H hH
  obtain ⟨N,hN⟩ := grow A
  let T := B+M+N+1
  let Q := A*4*C
  have hQ : 0 < Q := Nat.mul_pos (by omega) hC
  have ex : ∃ y ≥ b+T^H+1, y < 2^(L y/Q) * r (j+1) y := by
    apply Classical.byContradiction
    intro no
    exact hs ⟨Q,hQ,b+T^H+1,fun y hy => Nat.le_of_not_gt (fun h => no ⟨y,hy,h⟩)⟩
  obtain ⟨y,hy,hd⟩ := ex
  refine ⟨y,by omega,?_⟩
  intro n hny hyn
  have ht : T < n := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.pow_le_pow_left h H
    omega
  unfold T at ht
  apply transfer (by omega) hny (hB n (by omega)) hd
  have hv : L y/Q ≤ L n/(A*4) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < A*4)).mpr
    apply Nat.le_of_mul_le_mul_right _ hC
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.div_mul_le_self (L y) Q) (hM n (by omega) y hyn)
  have hu : 1 ≤ L n / A := (Nat.le_div_iff_mul_le hA).mpr (by
    rw [Nat.one_mul]; exact hN n (by omega))
  rw [← Nat.div_div_eq_div_mul (L n) A 4] at hv ⊢
  omega

#print axioms positive
#print axioms subadd
#print axioms mono
#print axioms window
#print axioms fixed_window
#print axioms power_windows
end AdjacentWindows
