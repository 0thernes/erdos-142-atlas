module
public import Std
@[expose] public section

/-!
# Weighted transfer on growing windows

The material through finite_joint comes from the second edition of
Transfers.lean. This standalone file has a distinct namespace.

The prelude through ap_unweighted_windows is the earlier Ratio.lean
by Alexander Stephen Donahue, repackaged in a fresh namespace.

The input is a chain of positive nondecreasing subadditive profiles.
No monotonicity in the chain index is required. For progression-free maxima,
take R i n = r_{3+i}(n). The endpoint separation is an explicit hypothesis.
No analytic estimate for these maxima is assumed by the environment.
-/

set_option autoImplicit false

namespace JointFrontier.LogTransfer

/-- The three interval properties used by the transfer. -/
structure Profile (f : Nat → Nat) : Prop where
  pos : ∀ n, 0 < n → 0 < f n
  mono : ∀ m n, m ≤ n → f m ≤ f n
  subadd : ∀ m n, f (m + n) ≤ f m + f n

/-- A nondecreasing reciprocal threshold. The constant weight 1 is allowed. -/
structure Weight (w : Nat → Nat) : Prop where
  pos : ∀ n, 0 < n → 0 < w n
  mono : ∀ m n, m ≤ n → w m ≤ w n

/-- The number of bad lengths in the closed interval [1,n]. -/
def exceptions (f g w : Nat → Nat) (K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => exceptions f g w K n + if K * w (n+1) * f (n+1) ≤ g (n+1) then 0 else 1

/-- A d-edge chain with arbitrarily large endpoint gaps relative to w^d. -/
def EndpointGap (R : Nat → Nat → Nat) (d : Nat) (w : Nat → Nat) : Prop :=
  ∀ B, ∃ n, B < n ∧ ((B + 1) * w n) ^ d * R 0 n ≤ R d n

/-- The denominator is positive at every tested length. At arbitrarily large
centres n the backward part of the window fills a fraction at least 1−1/L
of [1,n]. Parameters K and L can be chosen independently after j is fixed. -/
def Windows (f g w : Nat → Nat) : Prop :=
  ∀ L K B : Nat, 0 < L → 0 < K →
    ∃ n, B < n ∧
      (∀ t, n ≤ L * t → t ≤ L * n →
        0 < t ∧ 0 < g t ∧ 0 < w t ∧ K * w n * f t ≤ g t) ∧
      L * exceptions f g w K n ≤ n

theorem Profile.block {f : Nat → Nat} (hf : Profile f) (L : Nat) (hL : 0 < L)
    (t : Nat) : f (L * t) ≤ L * f t := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero => simp
    | succ L =>
      rw [Nat.succ_mul _ t, Nat.succ_mul _ (f t)]
      exact Nat.le_trans (hf.subadd _ _) (Nat.add_le_add (ih (Nat.succ_pos _)) (Nat.le_refl _))

/-- From the centre to either side costs at most one factor L. -/
theorem window {f g : Nat → Nat} (hf : Profile f) (hg : Profile g)
    {L C n t : Nat} (hL : 0 < L) (h : L * C * f n ≤ g n)
    (hleft : n ≤ L * t) (hright : t ≤ L * n) : C * f t ≤ g t := by
  rcases Nat.le_total t n with ht | ht
  · apply Nat.le_of_mul_le_mul_left _ hL
    calc
      L * (C * f t) = L * C * f t := (Nat.mul_assoc _ _ _).symm
      _ ≤ L * C * f n := Nat.mul_le_mul_left _ (hf.mono _ _ ht)
      _ ≤ g n := h
      _ ≤ g (L * t) := hg.mono _ _ hleft
      _ ≤ L * g t := hg.block L hL t
  · calc
      C * f t ≤ C * f (L * n) := Nat.mul_le_mul_left _ (hf.mono _ _ hright)
      _ ≤ C * (L * f n) := Nat.mul_le_mul_left _ (hf.block L hL n)
      _ = L * C * f n := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ g n := h
      _ ≤ g t := hg.mono _ _ ht

/-- At a fixed length, at least one adjacent pair realizes the geometric gap. -/
theorem adjacent (r : Nat → Nat) {d H : Nat} (hd : 0 < d)
    (h : H ^ d * r 0 ≤ r d) : ∃ j, j < d ∧ H * r j ≤ r (j+1) := by
  apply Classical.byContradiction
  intro hnone
  have step : ∀ i, i < d → r (i+1) < H * r i := by
    intro i hi
    exact Nat.lt_of_not_le (fun hle => hnone ⟨i, hi, hle⟩)
  have chain : ∀ i, i ≤ d → 0 < i → r i < H ^ i * r 0 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi _
      have hpre : r i ≤ H ^ i * r 0 := by
        by_cases hz : i = 0
        · simp [hz]
        · exact Nat.le_of_lt (ih (by omega) (by omega))
      calc
        r (i+1) < H * r i := step i hi
        _ ≤ H * (H ^ i * r 0) := Nat.mul_le_mul_left _ hpre
        _ = H ^ (i+1) * r 0 := by
          rw [Nat.pow_succ, Nat.mul_comm (H ^ i) H, Nat.mul_assoc]
  exact Nat.not_lt_of_ge h (chain d (Nat.le_refl _) hd)

/-- Finite pigeonhole with a cofinal, rather than eventual, conclusion. -/
theorem cofinalIndex (P : Nat → Nat → Prop) (d : Nat)
    (h : ∀ b, ∃ u, b ≤ u ∧ ∃ j, j < d ∧ P j u) :
    ∃ j, j < d ∧ ∀ b, ∃ u, b ≤ u ∧ P j u := by
  induction d with
  | zero =>
    obtain ⟨_, _, j, hj, _⟩ := h 0
    omega
  | succ d ih =>
    by_cases last : ∀ b, ∃ u, b ≤ u ∧ P d u
    · exact ⟨d, Nat.lt_succ_self _, last⟩
    obtain ⟨b₀, hb₀⟩ := Classical.not_forall.mp last
    have earlier : ∀ b, ∃ u, b ≤ u ∧ ∃ j, j < d ∧ P j u := by
      intro b
      obtain ⟨u, hu, j, hj, hp⟩ := h (b + b₀)
      have hne : j ≠ d := by
        intro he
        subst j
        exact hb₀ ⟨u, by omega, hp⟩
      exact ⟨u, by omega, j, by omega, hp⟩
    obtain ⟨j, hj, hp⟩ := ih earlier
    exact ⟨j, by omega, hp⟩

theorem exceptions_le (f g w : Nat → Nat) (K n : Nat) :
    exceptions f g w K n ≤ n := by
  induction n with
  | zero => simp [exceptions]
  | succ n ih =>
    rw [exceptions]
    split <;> omega

theorem exceptions_tail {f g w : Nat → Nat} {K n m : Nat}
    (h : ∀ t, m < t → t ≤ n → K * w t * f t ≤ g t) :
    exceptions f g w K n ≤ m := by
  induction n with
  | zero => simp [exceptions]
  | succ n ih =>
    by_cases hm : m < n + 1
    · rw [exceptions, ite_eq_left (h (n+1) hm (Nat.le_refl _)), Nat.add_zero]
      exact ih fun t ht htn => h t ht (by omega)
    · exact Nat.le_trans (exceptions_le _ _ _ _ _) (by omega)

/-- Fixed index, simultaneous two-sided windows and upper natural density one.
For each K and L positive, arbitrarily large n have at most n/L exceptions. -/
theorem fixed_windows {R : Nat → Nat → Nat} {d : Nat} {w : Nat → Nat}
    (hd : 0 < d) (hf : ∀ i, i ≤ d → Profile (R i))
    (hw : Weight w) (hgap : EndpointGap R d w) :
    ∃ j, j < d ∧ Windows (R j) (R (j+1)) w := by
  let P := fun j u : Nat => ∃ n, u < n ∧ (u+1) * w n * R j n ≤ R (j+1) n
  have someIndex : ∀ b, ∃ u, b ≤ u ∧ ∃ j, j < d ∧ P j u := by
    intro b
    obtain ⟨n, hn, h⟩ := hgap b
    obtain ⟨j, hj, hedge⟩ := adjacent (fun i => R i n) hd h
    exact ⟨b, Nat.le_refl _, j, hj, n, hn, hedge⟩
  obtain ⟨j, hj, hp⟩ := cofinalIndex P d someIndex
  refine ⟨j, hj, ?_⟩
  intro L K B hL _hK
  obtain ⟨u, hu, n, hn, hc⟩ := hp (B + L * K)
  have hctr : L * (K * w n) * R j n ≤ R (j+1) n := by
    rw [← Nat.mul_assoc L K]
    exact Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show L * K ≤ u + 1 by omega))) hc
  have hf₀ := hf j (by omega)
  have hf₁ := hf (j+1) hj
  have hwin := fun {t} (hl : n ≤ L * t) (hr : t ≤ L * n) =>
    window hf₀ hf₁ hL hctr hl hr
  refine ⟨n, by omega, ?_, ?_⟩
  · intro t hl hr
    have ht : 0 < t := by
      by_cases hzero : t = 0
      · rw [hzero, Nat.mul_zero] at hl
        omega
      · omega
    exact ⟨ht, hf₁.pos t ht, hw.pos t ht, hwin hl hr⟩
  · have tail : exceptions (R j) (R (j+1)) w K n ≤ n / L := by
      apply exceptions_tail
      intro t hlt htn
      have hl : n ≤ L * t := by
        rw [Nat.mul_comm]
        exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hL).mp hlt)
      have hr : t ≤ L * n := Nat.le_trans htn (Nat.le_mul_of_pos_left _ hL)
      exact Nat.le_trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hw.mono _ _ htn))) (hwin hl hr)
    exact Nat.le_trans (Nat.mul_le_mul_left _ tail) (Nat.mul_div_le _ _)

/-- A useful choice for an unbounded integer weight. The endpoint need only
dominate w^(2d) along a cofinal sequence of lengths. -/
theorem shrinking_windows {R : Nat → Nat → Nat} {d : Nat} {w : Nat → Nat}
    (hd : 0 < d) (hf : ∀ i, i ≤ d → Profile (R i))
    (hw : Weight w) (hu : ∀ b, ∃ n, b < w n)
    (he : ∀ b, ∃ n, b < n ∧ (w n * w n) ^ d * R 0 n ≤ R d n) :
    ∃ j, j < d ∧ Windows (R j) (R (j+1)) w := by
  apply fixed_windows hd hf hw
  intro B
  obtain ⟨m, hm⟩ := hu B
  obtain ⟨n, hn, h⟩ := he (B + m)
  have hweight : B + 1 ≤ w n := Nat.le_trans hm (hw.mono m n (by omega))
  exact ⟨n, by omega, Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hweight) d)) h⟩

/-- Ordinary liminf-zero endpoint separation, expressed without quotients. -/
theorem unweighted_windows {R : Nat → Nat → Nat} {d : Nat}
    (hd : 0 < d) (hf : ∀ i, i ≤ d → Profile (R i))
    (he : ∀ K B : Nat, ∃ n, B < n ∧ K * R 0 n ≤ R d n) :
    ∃ j, j < d ∧ Windows (R j) (R (j+1)) (fun _ => 1) := by
  apply fixed_windows hd hf ⟨fun _ _ => Nat.one_pos, fun _ _ _ => Nat.le_refl _⟩
  intro B
  exact he _ B

/-! ## Specialization to sets of integers

A Boolean indicator is read only at 0, …, n−1. A forbidden progression has
positive common difference, k terms, and every one of its terms in the support.
-/

namespace Interval

def Free (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d →
    (∀ i : Nat, i < k → a + i * d < n ∧ A (a + i * d) = true) → False

def count (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count A n + if A n then 1 else 0

theorem count_le (A : Nat → Bool) (n : Nat) : count A n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    split <;> omega

theorem count_split (A : Nat → Bool) (m n : Nat) :
    count A (m+n) = count A m + count (fun t => A (m+t)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [← Nat.add_assoc, count, ih, count, Nat.add_assoc]

def Maximum (k n r : Nat) : Prop :=
  (∃ A : Nat → Bool, Free k n A ∧ count A n = r) ∧
  (∀ A : Nat → Bool, Free k n A → count A n ≤ r)

private theorem max_of_bounded {P : Nat → Prop} (h : ∃ i, P i)
    (n : Nat) (hb : ∀ i, P i → i ≤ n) : ∃ m, P m ∧ ∀ i, P i → i ≤ m := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi, fun j hj => Nat.le_trans (hb j hj) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hs : P (n+1)
    · exact ⟨n+1, hs, hb⟩
    · apply ih
      intro i hi
      have hne : i ≠ n+1 := fun he => hs (he ▸ hi)
      have hle := hb i hi
      omega

theorem maximum_exists (k n : Nat) (hk : 0 < k) : ∃ r, Maximum k n r := by
  have empty : Free k n (fun _ => false) := by
    intro a d _ h
    have hbad := (h 0 hk).2
    contradiction
  let P := fun r => ∃ A : Nat → Bool, Free k n A ∧ count A n = r
  have h : ∃ r, P r := ⟨_, fun _ => false, empty, rfl⟩
  have hb : ∀ r, P r → r ≤ n := by
    rintro _ ⟨A, _, rfl⟩
    exact count_le A n
  obtain ⟨r, hm, hu⟩ := max_of_bounded h n hb
  exact ⟨r, hm, fun A ha => hu _ ⟨A, ha, rfl⟩⟩

/-- Only positive progression lengths have a maximum here. The proof of
positivity is an argument, so the function has no default on invalid inputs. -/
noncomputable def r (k : Nat) (hk : 0 < k) (n : Nat) : Nat :=
  Classical.choose (maximum_exists k n hk)

theorem r_spec (k : Nat) (hk : 0 < k) (n : Nat) : Maximum k n (r k hk n) :=
  Classical.choose_spec (maximum_exists k n hk)

theorem r_mono (k : Nat) (hk : 0 < k) (m n : Nat) (hmn : m ≤ n) :
    r k hk m ≤ r k hk n := by
  obtain ⟨A, hA, hsize⟩ := (r_spec k hk m).1
  let E := fun t => if t < m then A t else false
  have legal : Free k n E := by
    intro a d hd h
    apply hA a d hd
    intro i hi
    have ht := (h i hi).2
    unfold E at ht
    split at ht
    · exact ⟨by assumption, ht⟩
    · contradiction
  have agrees : ∀ t, t ≤ m → count E t = count A t := by
    intro t
    induction t with
    | zero => simp [count]
    | succ t ih =>
      intro ht
      rw [count, count, ih (by omega)]
      have hEt : E t = A t := ite_eq_left (show t < m from ht)
      rw [hEt]
  have hcnt : count E m ≤ count E n := by
    have hs := count_split E m (n-m)
    rw [Nat.add_sub_of_le hmn] at hs
    omega
  rw [← hsize, ← agrees m (Nat.le_refl _)]
  exact Nat.le_trans hcnt ((r_spec k hk n).2 E legal)

theorem r_subadd (k : Nat) (hk : 0 < k) (m n : Nat) :
    r k hk (m+n) ≤ r k hk m + r k hk n := by
  obtain ⟨A, hA, hsize⟩ := (r_spec k hk (m+n)).1
  have first : Free k m A := by
    intro a d hd h
    apply hA a d hd
    intro i hi
    exact ⟨Nat.lt_of_lt_of_le (h i hi).1 (Nat.le_add_right m n), (h i hi).2⟩
  have second : Free k n (fun t => A (m+t)) := by
    intro a d hd h
    apply hA (m+a) d hd
    intro i hi
    rw [Nat.add_assoc]
    have ht := (h i hi).1
    exact ⟨by omega, (h i hi).2⟩
  rw [← hsize, count_split]
  exact Nat.add_le_add ((r_spec k hk m).2 A first)
    ((r_spec k hk n).2 _ second)

theorem r_profile (k : Nat) (hk : 1 < k) :
    Profile (r k (Nat.lt_trans Nat.one_pos hk)) := by
  have hk₀ := Nat.lt_trans Nat.one_pos hk
  refine ⟨?_, r_mono k hk₀, r_subadd k hk₀⟩
  intro n hn
  have singleton : Free k 1 (fun _ => true) := by
    intro a d hd h
    have ht := (h 1 hk).1
    rw [Nat.one_mul] at ht
    omega
  have hone := (r_spec k hk₀ 1).2 _ singleton
  exact Nat.le_trans hone (r_mono k hk₀ 1 n hn)

/-- Index i corresponds to progression length i+3. -/
noncomputable def chain (i : Nat) : Nat → Nat := r (i+3) (by omega)

theorem chain_profile (i : Nat) : Profile (chain i) :=
  r_profile (i+3) (by omega)

/-- A direct interval version. The only hypothesis involving the unknown
extremal numbers is the stated endpoint separation. -/
theorem ap_windows {d : Nat} {w : Nat → Nat} (hd : 0 < d)
    (hw : Weight w) (hgap : EndpointGap chain d w) :
    ∃ j, j < d ∧ Windows (chain j) (chain (j+1)) w :=
  fixed_windows hd (fun i _ => chain_profile i) hw hgap

theorem ap_shrinking_windows {d : Nat} {w : Nat → Nat} (hd : 0 < d)
    (hw : Weight w) (hu : ∀ b, ∃ n, b < w n)
    (he : ∀ b, ∃ n, b < n ∧ (w n * w n) ^ d * chain 0 n ≤ chain d n) :
    ∃ j, j < d ∧ Windows (chain j) (chain (j+1)) w :=
  shrinking_windows hd (fun i _ => chain_profile i) hw hu he

theorem ap_unweighted_windows {d : Nat} (hd : 0 < d)
    (he : ∀ K B : Nat, ∃ n, B < n ∧ K * chain 0 n ≤ chain d n) :
    ∃ j, j < d ∧ Windows (chain j) (chain (j+1)) (fun _ => 1) :=
  unweighted_windows hd (fun i _ => chain_profile i) he

end Interval

/-! ## Periodic cutoff densities

A word is a Boolean function on the naturals, repeated with a positive
period. A bounded-step progression is interpreted in the infinite word.
This convention includes repeated residues modulo the chosen period.
-/

namespace Interval

abbrev Word := Nat → Bool

def Periodic (p : Nat) (A : Word) : Prop :=
  0 < p ∧ ∀ x, A (p+x) = A x

def Cutoff (k D : Nat) (A : Word) : Prop :=
  ∀ a d : Nat, 0 < d → d ≤ D → (∀ i < k, A (a+i*d) = true) → False

theorem count_overlap (A : Word) (p q : Nat) (ha : ∀ x, A (p+x) = A x) :
    count A (q*p) = q * count A p := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm (q*p), count_split, funext ha, ih,
      Nat.succ_mul, Nat.add_comm]

theorem block_upper {k D R : Nat} {A : Word} (hk : 2 ≤ k)
    (hm : Maximum k D R) (hc : Cutoff k D A) (q : Nat) :
    count A (q*D) ≤ q * R := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul, count_split]
    refine Nat.add_le_add ih (hm.2 _ ?_)
    intro a d hd h
    have h1 := (h 1 (by omega)).1
    rw [Nat.one_mul] at h1
    apply hc (q*D+a) d hd (by omega)
    intro i hi
    rw [Nat.add_assoc]
    exact (h i hi).2

theorem upper {k D R p : Nat} {A : Word} (hk : 2 ≤ k)
    (hm : Maximum k D R) (hc : Cutoff k D A) (hp : Periodic p A) :
    D * count A p ≤ p * R := by
  rw [← count_overlap _ _ _ hp.2, Nat.mul_comm D p]
  exact block_upper hk hm hc p

def pad (D : Nat) (A : Word) (x : Nat) : Bool :=
  if x % (2*D) < D then A (x % (2*D)) else false

theorem pad_period {D : Nat} (hd : 0 < D) (A : Word) : Periodic (2*D) (pad D A) := by
  refine ⟨by omega, ?_⟩
  intro x
  unfold pad
  rw [Nat.add_mod_left]

theorem pad_count {D : Nat} (hd : 0 < D) (A : Word) :
    count (pad D A) (2*D) = count A D := by
  have fst (x : Nat) (hx : x ≤ D) : count (pad D A) x = count A x := by
    induction x with
    | zero => rfl
    | succ x ih =>
      rw [count, count, ih (by omega)]
      have h : pad D A x = A x := by
        unfold pad
        rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      rw [h]
  have snd (x : Nat) (hx : x ≤ D) :
      count (fun i => pad D A (D+i)) x = 0 := by
    induction x with
    | zero => rfl
    | succ x ih =>
      rw [count, ih (by omega)]
      have h : pad D A (D+x) = false := by
        unfold pad
        rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
      simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [Nat.two_mul, count_split, fst D (Nat.le_refl _), snd D (Nat.le_refl _), Nat.add_zero]

theorem pad_free {k D : Nat} {A : Word} (h : Free k D A) :
    Cutoff k D (pad D A) := by
  intro a d hd hdD hall
  have hit (i : Nat) (hi : i < k) :
      (a+i*d) % (2*D) < D ∧ A ((a+i*d) % (2*D)) = true := by
    have hv := hall i hi
    unfold pad at hv
    split at hv
    · exact ⟨by assumption, hv⟩
    · contradiction
  apply h (a % (2*D)) d hd
  intro i hi
  have nowrap (j : Nat) (hj : j < k) :
      (a+j*d) % (2*D) = a % (2*D) + j*d := by
    induction j with
    | zero => simp
    | succ j ih =>
      have strict := (hit j (by omega)).1
      have hmod : (a+j*d+d) % (2*D) = (a+j*d) % (2*D) + d := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < 2*D by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [Nat.succ_mul, ← Nat.add_assoc, hmod, ih (by omega), Nat.add_assoc]
  rw [← nowrap i hi]
  exact hit i hi

theorem lower {k D R : Nat} (hd : 0 < D) (hm : Maximum k D R) :
    ∃ B : Word, Periodic (2*D) B ∧ Cutoff k D B ∧ count B (2*D) = R := by
  obtain ⟨A,hA,hsize⟩ := hm.1
  exact ⟨pad D A, pad_period hd _, pad_free hA, (pad_count hd A).trans hsize⟩

/-! ## Counting via a Boolean decision tree

Each leaf assigns each site 0,...,n-1 exactly once, all later sites false.
This avoids any use of cardinality of infinite-domain functions. -/

def putBit (n : Nat) (b : Bool) (A : Word) (x : Nat) : Bool :=
  if x = n then b else A x

open Classical in
noncomputable def ways : Nat → (Word → Prop) → Nat
  | 0, P => if P (fun _ => false) then 1 else 0
  | n+1, P => ways n (fun A => P (putBit n false A)) +
      ways n (fun A => P (putBit n true A))

noncomputable def I (k n : Nat) := ways n (Free k n)

theorem count_put (n : Nat) (b : Bool) (A : Word) :
    count (putBit n b A) (n+1) = count A n + if b then 1 else 0 := by
  have h (x : Nat) (hx : x ≤ n) : count (putBit n b A) x = count A x := by
    induction x with
    | zero => rfl
    | succ x ih =>
      rw [count, count, ih (by omega)]
      simp only [putBit, show x ≠ n by omega, ↓reduceIte]
  rw [count, h n (Nat.le_refl _)]
  simp only [putBit, ↓reduceIte]

theorem ways_zero (n : Nat) (P : Word → Prop) (h : ∀ A, P A → False) :
    ways n P = 0 := by
  induction n generalizing P with
  | zero => rw [ways, ite_eq_right (h _)]
  | succ n ih =>
    rw [ways, ih _ (fun A ha => h _ ha), ih _ (fun A ha => h _ ha)]

theorem ways_upper (n : Nat) (P : Word → Prop) (R : Nat)
    (h : ∀ A, P A → count A n ≤ R) : ways n P ≤ (n+1)^R := by
  induction n generalizing P R with
  | zero =>
    rw [ways]
    split <;> simp
  | succ n ih =>
    have first := ih (fun A => P (putBit n false A)) R (by
      intro A hA
      simpa only [count_put, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using h _ hA)
    rw [ways]
    cases R with
    | zero =>
      have hz : ways n (fun A => P (putBit n true A)) = 0 := by
        apply ways_zero
        intro A hA
        have he := h _ hA
        simp only [count_put, ↓reduceIte] at he
        omega
      rw [hz, Nat.add_zero, Nat.pow_zero]
      simpa only [Nat.pow_zero] using first
    | succ R =>
      have second := ih (fun A => P (putBit n true A)) R (by
        intro A hA
        have he := h _ hA
        simp only [count_put, ↓reduceIte] at he
        omega)
      apply Nat.le_trans (Nat.add_le_add first second)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hp := Nat.pow_le_pow_left (Nat.le_succ (n+1)) R
      calc
        _ = (n+1)^R * (n+1+1) := by rw [Nat.mul_succ _ (n+1)]
        _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem ways_lower (n : Nat) (P : Word → Prop) (A : Word)
    (h : ∀ B : Word, (∀ i < n, B i = true → A i = true) → P B) :
    2^count A n ≤ ways n P := by
  induction n generalizing P with
  | zero =>
    rw [count, Nat.pow_zero, ways, ite_eq_left (h _ (by intro i hi; omega))]
    exact Nat.le_refl _
  | succ n ih =>
    have branch (b : Bool) (hb : b = true → A n = true) :
        2^count A n ≤ ways n (fun B => P (putBit n b B)) := by
      apply ih
      intro B hB
      apply h
      intro i hi he
      unfold putBit at he
      split at he
      · subst i; exact hb he
      · exact hB _ (by omega) he
    have first := branch false (by intro h'; contradiction)
    rw [count, ways]
    cases hv : A n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans first (Nat.le_add_right _ _)
    | true =>
      simp only [↓reduceIte, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add first (branch true fun _ => hv)

theorem count_sandwich {k n R : Nat} (hm : Maximum k n R) :
    2^R ≤ I k n ∧ I k n ≤ (n+1)^R := by
  obtain ⟨A,hA,hsize⟩ := hm.1
  refine ⟨?_, ways_upper n _ R hm.2⟩
  rw [← hsize]
  apply ways_lower
  intro B sub a d hd hall
  apply hA a d hd
  intro i hi
  obtain ⟨lt,yes⟩ := hall i hi
  exact ⟨lt, sub _ lt yes⟩

/-! ## One exponent for all three comparisons -/

/-- The witness B is fixed before quantifying over any competing word A.
Index j corresponds to the adjacent progression lengths j+3 and j+4. -/
def Joint (j t H : Nat) : Prop :=
  0 < t ∧ 0 < H ∧ 0 < chain (j+1) t ∧
  H * chain j t ≤ chain (j+1) t ∧
  I (j+3) t ^ H ≤ I (j+4) t ∧
  ∃ B : Word, Periodic (2*t) B ∧ Cutoff (j+4) t B ∧
    count B (2*t) = chain (j+1) t ∧
    ∀ p : Nat, ∀ A : Word, Periodic p A → Cutoff (j+3) t A →
      H * (2*t) * count A p ≤ p * count B (2*t)

theorem finite_joint {j t H m : Nat} (ht : 0 < t) (hh : 0 < H)
    (hm : 2 ≤ m) (hlog : t+1 ≤ 2^m)
    (hgap : m * H * chain j t ≤ chain (j+1) t) : Joint j t H := by
  have hleft : Maximum (j+3) t (chain j t) := r_spec _ (by omega) t
  have hright : Maximum (j+4) t (chain (j+1) t) := r_spec _ (by omega) t
  have hmid : 2*H * chain j t ≤ chain (j+1) t :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)) hgap
  have hz : H * chain j t ≤ chain (j+1) t := by
    rw [Nat.mul_assoc] at hmid
    omega
  refine ⟨ht, hh, (chain_profile (j+1)).pos t ht, hz, ?_, ?_⟩
  · calc
      I (j+3) t ^ H ≤ ((t+1)^chain j t)^H :=
        Nat.pow_le_pow_left (count_sandwich hleft).2 _
      _ ≤ ((2^m)^chain j t)^H :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hlog _) _
      _ = 2^(m * H * chain j t) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_right_comm, Nat.mul_assoc]
      _ ≤ 2^chain (j+1) t := Nat.pow_le_pow_right (by decide) hgap
      _ ≤ I (j+4) t := (count_sandwich hright).1
  · obtain ⟨B,hB,hC,hcount⟩ := lower ht hright
    refine ⟨B,hB,hC,hcount,?_⟩
    intro p A hp hc
    calc
      H * (2*t) * count A p = 2*H * (t*count A p) := by ac_rfl
      _ ≤ 2*H * (p * chain j t) :=
        Nat.mul_le_mul_left _ (upper (by omega) hleft hc hp)
      _ = p * (2*H * chain j t) := by ac_rfl
      _ ≤ p * count B (2*t) := by rw [hcount]; exact Nat.mul_le_mul_left _ hmid


/- Uniformly growing width and comparison factor. -/
def Wide (L H : Nat → Nat) (j n : Nat) : Prop :=
  0 < n ∧ 0 < L n ∧ 0 < H n ∧
  ∀ t, n ≤ L n*t → t ≤ L n*n →
    ∀ h, 0 < h → h ≤ H n → Joint j t h

def Budget (d : Nat) (L H m : Nat → Nat) (n : Nat) : Prop :=
  0 < n ∧ 0 < L n ∧ 0 < H n ∧ 2 ≤ m n ∧ L n*n+1 ≤ 2^m n ∧
  (L n * (m n * H n))^d * chain 0 n ≤ chain d n

theorem wide_at {d n : Nat} {L H m : Nat → Nat} (hd : 0 < d)
    (h : Budget d L H m n) : ∃ j < d, Wide L H j n := by
  obtain ⟨hn,hL,hH,hm,hlog,hgap⟩ := h
  obtain ⟨j,hj,hctr⟩ := adjacent (fun i => chain i n) hd hgap
  refine ⟨j,hj,hn,hL,hH,?_⟩
  intro t hl hr a ha hle
  have ht : 0 < t := by
    by_cases hz : t = 0
    · rw [hz,Nat.mul_zero] at hl
      omega
    · omega
  apply finite_joint ht ha hm (by omega)
  have win := window (chain_profile j) (chain_profile (j+1)) hL hctr hl hr
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)) win

/-- Finite distributions are lists of centre and mass pairs.
    Repetitions are allowed. Entries of zero mass are immaterial. -/
abbrev Measure := List (Nat × Nat)

def total : Measure → Nat
  | [] => 0
  | x :: xs => x.2 + total xs

open Classical in
noncomputable def mass (P : Nat → Nat → Prop) (j : Nat) : Measure → Nat
  | [] => 0
  | x :: xs => (if P j x.1 then x.2 else 0) + mass P j xs

private def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => sumTo f d + f d

private theorem sumTo_add (f g : Nat → Nat) (d : Nat) :
    sumTo (fun j => f j + g j) d = sumTo f d + sumTo g d := by
  induction d with
  | zero => simp [sumTo]
  | succ d ih =>
    simp only [sumTo, ih]
    omega

private theorem sumTo_term (f : Nat → Nat) (d i : Nat) (hi : i < d) :
    f i ≤ sumTo f d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [sumTo]
    by_cases h : i = d
    · subst i; omega
    · have := ih (by omega)
      omega

private theorem sumTo_cap (f : Nat → Nat) (d a : Nat) (h : ∀ i < d, f i ≤ a) :
    sumTo f d ≤ d*a := by
  induction d with
  | zero => simp [sumTo]
  | succ d ih =>
    rw [sumTo, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h d (by omega))

private theorem largest (f : Nat → Nat) (d : Nat) (hd : 0 < d) :
    ∃ j < d, ∀ i < d, f i ≤ f j := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · exact ⟨0,by omega,fun i hi => by simp [show i = 0 by omega]⟩
    obtain ⟨j,hj,hmax⟩ := ih (by omega)
    by_cases le : f d ≤ f j
    · refine ⟨j,by omega,?_⟩
      intro i hi
      by_cases eq : i = d
      · exact eq.symm ▸ le
      · exact hmax i (by omega)
    · refine ⟨d,by omega,?_⟩
      intro i hi
      by_cases eq : i = d
      · simp [eq]
      · exact Nat.le_trans (hmax i (by omega)) (by omega)

private theorem covers_mass (P : Nat → Nat → Prop) (d : Nat) (xs : Measure)
    (h : ∀ x ∈ xs, 0 < x.2 → ∃ j < d, P j x.1) :
    total xs ≤ sumTo (fun i => mass P i xs) d := by
  classical
  induction xs with
  | nil =>
    rw [total]
    exact Nat.zero_le _
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    let f (i : Nat) := if P i x.1 then x.2 else 0
    have head : x.2 ≤ sumTo f d := by
      by_cases hz : 0 < x.2
      · obtain ⟨j,hj,hp⟩ := h x (by simp) hz
        have hh := sumTo_term f d j hj
        simpa only [f, hp, ite_true] using hh
      · omega
    rw [total]
    change x.2 + total xs ≤ sumTo (fun i => f i + mass P i xs) d
    rw [sumTo_add f (fun i => mass P i xs)]
    exact Nat.add_le_add head tail

theorem mass_bound (P : Nat → Nat → Prop) {d : Nat} (hd : 0 < d) (xs : Measure)
    (h : ∀ x ∈ xs, 0 < x.2 → ∃ j < d, P j x.1) :
    ∃ j < d, total xs ≤ d * mass P j xs := by
  obtain ⟨j,hj,hmax⟩ := largest (fun i => mass P i xs) d hd
  exact ⟨j,hj,Nat.le_trans (covers_mass P d xs h)
    (sumTo_cap (fun i => mass P i xs) d _ hmax)⟩

/-- The selected adjacent index may depend on the sequence of distributions.
    All comparison factors up through H n work throughout every selected window. -/
theorem weighted_windows {d n₀ : Nat} {L H m : Nat → Nat} (hd : 0 < d)
    (hgap : ∀ n, n₀ ≤ n → Budget d L H m n)
    (samples : Nat → Measure)
    (nonzero : ∀ u, 0 < total (samples u))
    (supp : ∀ u, ∀ x ∈ samples u, 0 < x.2 → n₀ ≤ x.1) :
    ∃ j < d, ∀ b, ∃ u, b ≤ u ∧ 0 < total (samples u) ∧
      total (samples u) ≤ d * mass (Wide L H) j (samples u) := by
  apply cofinalIndex (fun j u => 0 < total (samples u) ∧
    total (samples u) ≤ d * mass (Wide L H) j (samples u)) d
  intro b
  obtain ⟨j,hj,hm⟩ := mass_bound (Wide L H) hd (samples b)
    (fun x hx hp => wide_at hd (hgap x.1 (supp b x hx hp)))
  exact ⟨b,Nat.le_refl _,j,hj,nonzero b,hm⟩

#print axioms wide_at
#print axioms mass_bound
#print axioms weighted_windows

end Interval
end JointFrontier.LogTransfer
