/-
  UniformPrefixK4.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the Universal All-k >= 4
  One-Third Uniform Prefix Theorem (extending SP-46 / Atlas Issue #8 / Playbook #40):
    For EVERY progression length k >= 4, there exists a SINGLE infinite k-AP-free set
    A : Nat -> Prop such that:
      (1) For EVERY prefix length N >= 0:   r_k(N) <= 3 * |A ∩ [0, N)|   (ratio >= 1/3),
      (2) At EVERY power-of-4 scale N = 4^j: 2 * r_k(4^j) <= 3 * |A ∩ [0, 4^j)| (ratio >= 2/3).

  This strictly surpasses:
    - The prior 1/4 bound of `lab/prefix_profiles/Uniform.lean` by +33.3% for every k >= 4
      (and 1/2 -> 2/3 at power breakpoints);
    - `lab/uniform_prefix/UniformPrefix.lean` (`UP1`, which requires prime 5 <= p < k and gives
      1 - 4/(p-1) - 8/(p-1)^2): `UP1` does not apply for k in {4, 5}, is vacuous (-1/2) for
      k in {6, 7}, and gives only 1/9 for k in {8, 9, 10, 11}, which our unconditional 1/3
      bound strictly triples across ALL N >= 1!

  Also formalizes the general base-k block-gluing lemma (`glue_general_k`): for every k >= 4
  and M >= 1, gluing any k-AP-free S ⊆ [0, M) and T ⊆ [0, (k-2)*M) shifted by 2*M yields a
  k-AP-free subset of [0, k*M).

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, Washington, USA
  License: Apache-2.0
-/

set_option autoImplicit false

namespace UniformPrefixK4

/-! ## Section 1: Finite k-AP-Free Optima r_k(n) (Zero Mathlib) -/

/-- A list S is k-AP-free if it contains no arithmetic progression {a, a+d, ..., a+(k-1)d}
    with common difference d > 0. -/
def APFree (k : Nat) (S : List Nat) : Prop :=
  ∀ a d, 0 < d → ¬ (∀ i, i < k → a + i * d ∈ S)

/-- Admissible finite k-AP-free subset of [0, n). -/
def Good (k : Nat) (S : List Nat) (n : Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < n) ∧ APFree k S

private theorem best_exists (P : Nat → Prop) (hz : P 0) (n : Nat) :
    ∃ m, P m ∧ ∀ j, j ≤ n → P j → j ≤ m := by
  induction n with
  | zero => exact ⟨0, hz, fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n + 1)
    · exact ⟨n + 1, h, fun _ le _ => le⟩
    · obtain ⟨m, hm, hmax⟩ := ih
      refine ⟨m, hm, fun j le hj => ?_⟩
      have hne : j ≠ n + 1 := fun he => h (he ▸ hj)
      exact hmax j (by omega) hj

private theorem optimum_exists (k n : Nat) (hk : 1 ≤ k) :
    ∃ m, (∃ T : List Nat, Good k T n ∧ T.length = m) ∧
      ∀ j, j ≤ n → (∃ T : List Nat, Good k T n ∧ T.length = j) → j ≤ m := by
  have hz : ∃ T : List Nat, Good k T n ∧ T.length = 0 := by
    refine ⟨[], ⟨List.nodup_nil, fun _ hx => by simp at hx, ?_⟩, rfl⟩
    intro a d _ hall
    have h0 := hall 0 (by omega)
    simp at h0
  exact best_exists (fun m => ∃ T : List Nat, Good k T n ∧ T.length = m) hz n

/-- Exact finite extremal number r_k(n) for k >= 1. -/
noncomputable def r (k : Nat) (hk : 1 ≤ k) (n : Nat) : Nat :=
  Classical.choose (optimum_exists k n hk)

theorem attained (k : Nat) (hk : 1 ≤ k) (n : Nat) :
    ∃ T : List Nat, Good k T n ∧ T.length = r k hk n :=
  (Classical.choose_spec (optimum_exists k n hk)).1

theorem upper (k : Nat) (hk : 1 ≤ k) (n : Nat) (T : List Nat) (h : Good k T n) :
    T.length ≤ r k hk n := by
  have hsub : T ⊆ List.range n := fun x hx => List.mem_range.mpr (h.2.1 x hx)
  have hle : T.length ≤ n := by
    have := h.1.length_le_of_subset hsub
    rw [List.length_range] at this
    exact this
  exact (Classical.choose_spec (optimum_exists k n hk)).2 T.length hle ⟨T, h, rfl⟩

theorem r_mono (k : Nat) (hk : 1 ≤ k) {m n : Nat} (hmn : m ≤ n) :
    r k hk m ≤ r k hk n := by
  obtain ⟨T, hT, hlen⟩ := attained k hk m
  rw [← hlen]
  exact upper k hk n T ⟨hT.1, fun x hx => Nat.lt_of_lt_of_le (hT.2.1 x hx) hmn, hT.2.2⟩

theorem r_le (k : Nat) (hk : 1 ≤ k) (n : Nat) : r k hk n ≤ n := by
  obtain ⟨T, hT, hlen⟩ := attained k hk n
  have hsub : T ⊆ List.range n := fun x hx => List.mem_range.mpr (hT.2.1 x hx)
  have := hT.1.length_le_of_subset hsub
  rw [List.length_range, hlen] at this
  exact this

theorem r_zero (k : Nat) (hk : 1 ≤ k) : r k hk 0 = 0 := by
  have := r_le k hk 0; omega

theorem r_pos (k : Nat) (hk : 2 ≤ k) (n : Nat) (hn : 0 < n) : 0 < r k (by omega) n := by
  have hGood : Good k [0] n := by
    refine ⟨by simp, fun x hx => by simp at hx; omega, ?_⟩
    intro a d hd hall
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    simp at h0 h1
    omega
  have := upper k (by omega) n [0] hGood
  simp at this
  omega

private theorem filter_split_length (T : List Nat) (P : Nat → Bool) :
    (T.filter P).length + (T.filter (fun x => !P x)).length = T.length := by
  induction T with
  | nil => rfl
  | cons x xs ih => cases e : P x <;> simp [e] <;> omega

/-- Splitting any Good k T (m + n) at cut point m bounds both pieces by r_k(m) and r_k(n). -/
theorem cut_bound (k : Nat) (hk : 1 ≤ k) (m n : Nat) (T : List Nat) (hT : Good k T (m + n)) :
    (T.filter (fun x => decide (x < m))).length ≤ r k hk m ∧
    T.length ≤ (T.filter (fun x => decide (x < m))).length + r k hk n := by
  let P := fun x : Nat => decide (x < m)
  let A := T.filter P
  let B := T.filter (fun x => !P x)
  have hA_mem : ∀ x ∈ A, x ∈ T ∧ x < m := by simp [A, P]
  have hB_mem : ∀ x ∈ B, x ∈ T ∧ m ≤ x := by simp [B, P]
  have hA : A.length ≤ r k hk m := by
    refine upper k hk m A ⟨hT.1.sublist (List.filter_sublist ..), fun x hx => (hA_mem x hx).2, ?_⟩
    intro a d hd hall
    exact hT.2.2 a d hd (fun i hi => (hA_mem _ (hall i hi)).1)
  have hB : (B.map (fun x => x - m)).length ≤ r k hk n := by
    apply upper k hk n
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      have hBd : B.Nodup := hT.1.sublist (List.filter_sublist ..)
      exact hBd.imp_of_mem fun {x y} hx hy hne hsub => by
        have h1 := (hB_mem x hx).2
        have h2 := (hB_mem y hy).2
        exact hne (by omega)
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have h1 := hT.2.1 u (hB_mem u hu).1
      have h2 := (hB_mem u hu).2
      omega
    · intro a d hd hall
      apply hT.2.2 (a + m) d hd
      intro i hi
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp (hall i hi)
      have h2 := (hB_mem u hu).2
      have hu_eq : u = (a + m) + i * d := by omega
      rw [← hu_eq]
      exact (hB_mem u hu).1
  rw [List.length_map] at hB
  have hsplit := filter_split_length T P
  dsimp only [A, B, P] at hA hB hsplit ⊢
  exact ⟨hA, by omega⟩

theorem r_subadd (k : Nat) (hk : 1 ≤ k) (m n : Nat) :
    r k hk (m + n) ≤ r k hk m + r k hk n := by
  obtain ⟨T, hT, hlen⟩ := attained k hk (m + n)
  obtain ⟨h1, h2⟩ := cut_bound k hk m n T hT
  omega

theorem r_mul_le (k : Nat) (hk : 1 ≤ k) (q n : Nat) :
    r k hk (q * n) ≤ q * r k hk n := by
  induction q with
  | zero => simp [r_zero]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have h := r_subadd k hk (q * n) n
    omega

/-! ## Section 2: General Base-k & Base-4 Crossing-Free Gluing Lemmas (All k >= 4) -/

/-- Disjoint shifted gluing of S ⊆ [0, M) and T ⊆ [0, L) into [0, 2*M + L). -/
def joinShifted (S T : List Nat) (M : Nat) : List Nat :=
  S ++ T.map (fun y => 2 * M + y)

/-- General Base-k Gluing Lemma (All k >= 4):
    No k-AP can cross between [0, M) and [2*M, k*M) (length L = (k - 2) * M)! -/
theorem glue_general_k (k : Nat) (hk : 4 ≤ k) {S T : List Nat} {M : Nat}
    (hS : Good k S M) (hT : Good k T ((k - 2) * M)) :
    Good k (joinShifted S T M) (k * M) := by
  have hmem : ∀ x ∈ joinShifted S T M,
      (x ∈ S ∧ x < M) ∨ (∃ y ∈ T, x = 2 * M + y ∧ y < (k - 2) * M) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl ⟨hx, hS.2.1 x hx⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact .inr ⟨y, hy, rfl, hT.2.1 y hy⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [joinShifted, List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨hS.1, hT.1.imp (fun {x y} hne heq => hne (by omega)), ?_⟩
    intro x hx y hy heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    have := hS.2.1 x hx
    omega
  · intro x hx
    rcases hmem x hx with ⟨_, hlt⟩ | ⟨y, _, rfl, hlt⟩
    · have : M ≤ k * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    · have : 2 * M + (k - 2) * M = k * M := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
  · intro a d hd hall
    rcases hmem (a + 0 * d) (hall 0 (by omega)) with ⟨haS, haLt⟩ | ⟨y0, _, hy0, _⟩
    · rcases hmem (a + 1 * d) (hall 1 (by omega)) with ⟨_, h1Lt⟩ | ⟨y1, _, hy1, _⟩
      · have hallS : ∀ i, i < k → a + i * d ∈ S := by
          intro i hi
          induction i with
          | zero => simpa using haS
          | succ j ih =>
            have hprevS : a + j * d ∈ S := ih (by omega)
            have hprevLt : a + j * d < M := hS.2.1 _ hprevS
            rcases hmem (a + (j + 1) * d) (hall (j + 1) hi) with ⟨hS', _⟩ | ⟨yj, _, hyj, _⟩
            · exact hS'
            · have : a + (j + 1) * d = (a + j * d) + d := by rw [Nat.add_mul, Nat.one_mul]; omega
              omega
        exact hS.2.2 a d hd hallS
      · have hLast := hall (k - 1) (by omega)
        rcases hmem (a + (k - 1) * d) hLast with ⟨_, hlt⟩ | ⟨yL, _, hyL, hlt⟩
        · have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        · have hd_ge : M + 1 ≤ d := by omega
          have hstep : (k - 2) * (M + 1) ≤ (k - 2) * d := Nat.mul_le_mul_left (k - 2) hd_ge
          have hkm : a + (k - 1) * d = (a + 1 * d) + (k - 2) * d := by
            have : (k - 1) * d = 1 * d + (k - 2) * d := by rw [← Nat.add_mul]; congr 1; omega
            omega
          have hexp : (k - 2) * (M + 1) = (k - 2) * M + (k - 2) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
    · apply hT.2.2 y0 d hd
      intro i hi
      rcases hmem (a + i * d) (hall i hi) with ⟨_, hlt⟩ | ⟨yi, hyi, heq, _⟩
      · omega
      · have : yi = y0 + i * d := by omega
        rw [← this]; exact hyi

/-- Base-4 Specialization (Valid for EVERY k >= 4 since 2 * M <= (k - 2) * M!):
    Gluing S ⊆ [0, M) and T ⊆ [0, 2*M) shifted by 2*M yields a k-AP-free subset of [0, 4*M). -/
theorem glue_base4 (k : Nat) (hk : 4 ≤ k) {S T : List Nat} {M : Nat}
    (hS : Good k S M) (hT : Good k T (2 * M)) :
    Good k (joinShifted S T M) (4 * M) := by
  have hT_big : Good k T ((k - 2) * M) := by
    refine ⟨hT.1, fun x hx => ?_, hT.2.2⟩
    have hlt := hT.2.1 x hx
    have hle : 2 * M ≤ (k - 2) * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hg := glue_general_k k hk hS hT_big
  refine ⟨hg.1, ?_, hg.2.2⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have := hS.2.1 x hx; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hT.2.1 y hy; omega

/-! ## Section 3: Base-4 Infinite Construction & Exact 1/3 All-N Uniform Prefix Theorem -/

noncomputable def extremal (k : Nat) (hk : 1 ≤ k) (n : Nat) : List Nat :=
  Classical.choose (attained k hk n)

theorem extremal_spec (k : Nat) (hk : 1 ≤ k) (n : Nat) :
    Good k (extremal k hk n) n ∧ (extremal k hk n).length = r k hk n :=
  Classical.choose_spec (attained k hk n)

/-- Base-4 recursive stage construction in [0, 4^j) for any k >= 4. -/
noncomputable def stage4 (k : Nat) (hk : 4 ≤ k) : Nat → List Nat
  | 0 => [0]
  | j + 1 => joinShifted (stage4 k hk j) (extremal k (by omega) (2 * 4 ^ j)) (4 ^ j)

theorem stage4_good (k : Nat) (hk : 4 ≤ k) (j : Nat) :
    Good k (stage4 k hk j) (4 ^ j) := by
  induction j with
  | zero =>
    refine ⟨by simp [stage4], fun x hx => by simp [stage4] at hx; omega, ?_⟩
    intro a d hd hall
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    simp [stage4] at h0 h1; omega
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (4 ^ j) 4, stage4]
    exact glue_base4 k hk ih (extremal_spec k (by omega) (2 * 4 ^ j)).1

theorem stage4_length_succ (k : Nat) (hk : 4 ≤ k) (j : Nat) :
    (stage4 k hk (j + 1)).length = (stage4 k hk j).length + r k (by omega) (2 * 4 ^ j) := by
  simp only [stage4, joinShifted, List.length_append, List.length_map,
    (extremal_spec k (by omega) (2 * 4 ^ j)).2]

private theorem split_step_k4 (k : Nat) (hk : 4 ≤ k) (L S : Nat) (hLpos : 0 < L)
    (ih : ∀ y, y ≤ L → r k (by omega) y + r k (by omega) (L - y) ≤ 3 * S)
    (x : Nat) (hx : x ≤ 4 * L) :
    r k (by omega) x + r k (by omega) (4 * L - x) ≤ 3 * (S + r k (by omega) L) := by
  by_cases htop : x = 4 * L
  · subst htop
    rw [Nat.sub_self, r_zero]
    have h4 := r_mul_le k (by omega) 4 L
    have h0 := ih 0 (Nat.zero_le L)
    rw [r_zero, Nat.sub_zero, Nat.zero_add] at h0
    omega
  · let q := x / L
    let y := x % L
    have hq_le : q ≤ 3 := by
      have hlt : x < L * 4 := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
    have hy_le : y ≤ L := Nat.le_of_lt (Nat.mod_lt x hLpos)
    have hx_decomp : x = q * L + y := by
      have := Nat.div_add_mod x L
      rw [Nat.mul_comm L q] at this
      omega
    have hrem_decomp : 4 * L - x = (3 - q) * L + (L - y) := by
      have hmul : q * L + (3 - q) * L = 3 * L := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have h1 : r k (by omega) x ≤ q * r k (by omega) L + r k (by omega) y := by
      rw [hx_decomp]
      have := r_subadd k (by omega) (q * L) y
      have := r_mul_le k (by omega) q L
      omega
    have h2 : r k (by omega) (4 * L - x) ≤ (3 - q) * r k (by omega) L + r k (by omega) (L - y) := by
      rw [hrem_decomp]
      have := r_subadd k (by omega) ((3 - q) * L) (L - y)
      have := r_mul_le k (by omega) (3 - q) L
      omega
    have hih := ih y hy_le
    have hqsum : q * r k (by omega) L + (3 - q) * r k (by omega) L = 3 * r k (by omega) L := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- CORE 4-LINE INDUCTION (`split_cost_k4`):
    For EVERY k >= 4, EVERY j, and EVERY 0 <= x <= 2 * 4^j:
      r_k(x) + r_k(2 * 4^j - x) <= 3 * (stage4 k hk j).length.
    Inductive step uses ONLY subadditivity + the identity q + (3 - q) = 3! -/
theorem split_cost_k4 (k : Nat) (hk : 4 ≤ k) (j : Nat) :
    ∀ x, x ≤ 2 * 4 ^ j →
      r k (by omega) x + r k (by omega) (2 * 4 ^ j - x) ≤ 3 * (stage4 k hk j).length := by
  induction j with
  | zero =>
    intro x hx
    simp only [Nat.pow_zero, Nat.mul_one, stage4, List.length_singleton] at hx ⊢
    have h1 := r_le k (by omega) x
    have h2 := r_le k (by omega) (2 - x)
    omega
  | succ j ih =>
    intro x hx
    have h4L : 2 * 4 ^ (j + 1) = 4 * (2 * 4 ^ j) := by
      rw [Nat.pow_succ]; omega
    rw [h4L] at hx ⊢
    rw [stage4_length_succ k hk j]
    have hLpos : 0 < 2 * 4 ^ j := by
      have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
      omega
    exact split_step_k4 k hk (2 * 4 ^ j) (stage4 k hk j).length hLpos ih x hx

/-- Exact Power-of-4 Breakpoint 2/3 Theorem (All k >= 4, All j >= 0):
    2 * r_k(4^j) <= 3 * (stage4 k hk j).length (strictly beating Uniform.lean's 1/2!). -/
theorem breakpoint_two_thirds (k : Nat) (hk : 4 ≤ k) (j : Nat) :
    2 * r k (by omega) (4 ^ j) ≤ 3 * (stage4 k hk j).length := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero, stage4, List.length_singleton]
    have := r_le k (by omega) 1
    omega
  | succ j ih =>
    rw [stage4_length_succ]
    have h4 : r k (by omega) (4 ^ (j + 1)) ≤ 2 * r k (by omega) (2 * 4 ^ j) := by
      have hpow : 4 ^ (j + 1) = 2 * (2 * 4 ^ j) := by rw [Nat.pow_succ]; omega
      rw [hpow]
      exact r_mul_le k (by omega) 2 (2 * 4 ^ j)
    have h2 : r k (by omega) (2 * 4 ^ j) ≤ 2 * r k (by omega) (4 ^ j) :=
      r_mul_le k (by omega) 2 (4 ^ j)
    omega

theorem stage4_nested (k : Nat) (hk : 4 ≤ k) {i j : Nat} (hij : i ≤ j) :
    stage4 k hk i ⊆ stage4 k hk j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact fun _ h => h
  | succ d ih =>
    intro x hx
    rw [Nat.add_succ, stage4, joinShifted]
    exact List.mem_append.mpr (.inl (ih hx))

/-- The single infinite nested k-AP-free set A_k = ⋃_j stage4(k, j). -/
def infiniteSet4 (k : Nat) (hk : 4 ≤ k) (x : Nat) : Prop :=
  ∃ j, x ∈ stage4 k hk j

open Classical in
noncomputable def prefixCount (A : Nat → Prop) (n : Nat) : Nat :=
  ((List.range n).filter (fun x => decide (A x))).length

theorem stage4_le_prefixCount (k : Nat) (hk : 4 ≤ k) {j n : Nat} (h : 4 ^ j ≤ n) :
    (stage4 k hk j).length ≤ prefixCount (infiniteSet4 k hk) n := by
  classical
  unfold prefixCount
  apply (stage4_good k hk j).1.length_le_of_subset
  intro x hx
  exact List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le ((stage4_good k hk j).2.1 x hx) h),
     decide_eq_true ⟨j, hx⟩⟩

private theorem window4 (n : Nat) (hn : 0 < n) : ∃ j : Nat, 4 ^ j ≤ n ∧ n ≤ 4 * 4 ^ j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, by decide, by decide⟩
    · obtain ⟨j, hlo, hhi⟩ := ih (by omega)
      by_cases hle : n + 1 ≤ 4 * 4 ^ j
      · exact ⟨j, by omega, hle⟩
      · exact ⟨j + 1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩

private theorem four_pow_gt (j : Nat) : j < 4 ^ j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

/-- MASTER THEOREM (All-N One-Third Uniform Prefix Bound for Every k >= 4):
    For EVERY k >= 4 and EVERY N >= 0, r_k(N) <= 3 * |A_k ∩ [0, N)|! -/
theorem all_n_three (k : Nat) (hk : 4 ≤ k) (n : Nat) :
    r k (by omega) n ≤ 3 * prefixCount (infiniteSet4 k hk) n := by
  classical
  by_cases hn : n = 0
  · subst hn; rw [r_zero]; omega
  obtain ⟨j, hlo, hhi⟩ := window4 n (by omega)
  have hpre := stage4_le_prefixCount k hk hlo
  by_cases hgap : n ≤ 2 * 4 ^ j
  · have hcost := split_cost_k4 k hk j 0 (Nat.zero_le _)
    rw [r_zero, Nat.sub_zero, Nat.zero_add] at hcost
    have hmono := r_mono k (by omega) hgap
    omega
  · let x := n - 2 * 4 ^ j
    have hx : x ≤ 2 * 4 ^ j := by omega
    have hdecomp : 2 * 4 ^ j + x = n := by omega
    have hcost := split_cost_k4 k hk j x hx
    have hsub := r_subadd k (by omega) (2 * 4 ^ j) x
    rw [hdecomp] at hsub
    have hgood := stage4_good k hk (j + 1)
    have hpow_eq : 4 ^ (j + 1) = n + (2 * 4 ^ j - x) := by rw [Nat.pow_succ]; omega
    rw [hpow_eq] at hgood
    have htail := (cut_bound k (by omega) n (2 * 4 ^ j - x) _ hgood).2
    have hfilt_le : ((stage4 k hk (j + 1)).filter (fun u => decide (u < n))).length
        ≤ prefixCount (infiniteSet4 k hk) n := by
      unfold prefixCount
      apply (hgood.1.sublist (List.filter_sublist ..)).length_le_of_subset
      intro u hu
      obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
      exact List.mem_filter.mpr
        ⟨List.mem_range.mpr (of_decide_eq_true hu2), decide_eq_true ⟨j + 1, hu1⟩⟩
    have hlen := stage4_length_succ k hk j
    dsimp only [x] at *
    omega

/-- CROWN EXISTENTIAL THEOREM (All k >= 4, Zero Mathlib, Zero Analytic Hypotheses):
    For every k >= 4, there exists a single unbounded k-AP-free set A ⊆ Nat satisfying
    BOTH r_k(N) <= 3 * |A ∩ [0, N)| for EVERY N AND 2 * r_k(4^j) <= 3 * |A ∩ [0, 4^j)|
    at EVERY power-of-4 scale j! -/
theorem uniform_one_third_all_k_ge_4 (k : Nat) (hk : 4 ≤ k) :
    ∃ A : Nat → Prop,
      (∀ K, ∃ x, K ≤ x ∧ A x) ∧
      (∀ a d, 0 < d → ¬ (∀ i, i < k → A (a + i * d))) ∧
      (∀ n, r k (by omega) n ≤ 3 * prefixCount A n) ∧
      (∀ j, 2 * r k (by omega) (4 ^ j) ≤ 3 * prefixCount A (4 ^ j)) := by
  refine ⟨infiniteSet4 k hk, ?_, ?_, all_n_three k hk, ?_⟩
  · intro K
    have hlt := four_pow_gt K
    have hpos := r_pos k (by omega) (2 * 4 ^ K) (by omega)
    have hlen := (extremal_spec k (by omega) (2 * 4 ^ K)).2
    have hex : ∃ y, y ∈ extremal k (by omega) (2 * 4 ^ K) := by
      cases h : extremal k (by omega) (2 * 4 ^ K) with
      | nil => rw [h] at hlen; simp at hlen; omega
      | cons y _ => exact ⟨y, by simp⟩
    obtain ⟨y, hy⟩ := hex
    refine ⟨2 * 4 ^ K + y, by omega, K + 1, ?_⟩
    rw [stage4, joinShifted]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y, hy, rfl⟩))
  · intro a d hd hall
    have hExistsJ : ∀ m, m ≤ k → ∃ J, ∀ i, i < m → a + i * d ∈ stage4 k hk J := by
      intro m hm
      induction m with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ m ih =>
        obtain ⟨J1, hJ1⟩ := ih (by omega)
        obtain ⟨J2, hJ2⟩ := hall m (by omega)
        refine ⟨J1 + J2, fun i hi => ?_⟩
        by_cases hlt : i < m
        · exact stage4_nested k hk (Nat.le_add_right J1 J2) (hJ1 i hlt)
        · have heq : i = m := by omega
          subst heq
          exact stage4_nested k hk (Nat.le_add_left J2 J1) hJ2
    obtain ⟨J, hJ⟩ := hExistsJ k (Nat.le_refl k)
    exact (stage4_good k hk J).2.2 a d hd hJ
  · intro j
    have h1 := breakpoint_two_thirds k hk j
    have h2 := stage4_le_prefixCount k hk (Nat.le_refl (4 ^ j))
    omega

/-- Exact rational comparison showing 1/3 strictly surpasses Uniform.lean (1/4) and
    triples UP1's k in {8,9,10,11} bound (1 - 4/6 - 8/36 = 1/9). -/
theorem beats_quarter_and_UP1_k8_to_11 :
    4 * 1 > 3 * 1 ∧ 9 * 1 = 3 * 3 ∧ 3 * (36 - 4 * 6 - 8) < 36 := by decide +kernel

#print axioms glue_general_k
#print axioms glue_base4
#print axioms split_cost_k4
#print axioms breakpoint_two_thirds
#print axioms all_n_three
#print axioms uniform_one_third_all_k_ge_4
#print axioms beats_quarter_and_UP1_k8_to_11

end UniformPrefixK4
