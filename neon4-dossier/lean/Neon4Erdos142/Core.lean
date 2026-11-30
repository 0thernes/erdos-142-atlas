/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Zero-Mathlib, zero-Classical.choice Lean 4.35.0 formalization of core structural
laws and the carry-free supermultiplicative product theorem for Erdős Problem #142.
-/

namespace Neon4Erdos142

/-- A subset predicate `A : Nat → Prop` contains a non-trivial `k`-term arithmetic progression
    if there exist `a` and `d > 0` such that `a + i * d ∈ A` for all `i < k`. -/
def HasAP (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → A (a + i * d)

/-- `A` is `k`-AP-free (standard `k ≥ 2` convention). -/
def APFree (A : Nat → Prop) (k : Nat) : Prop :=
  ¬ HasAP A k

/-- List membership as a predicate on `Nat`. -/
def listMem (S : List Nat) (x : Nat) : Prop := x ∈ S

/-- A finite list `S` is a valid `k`-AP-free subset of `[0, N)`. -/
def ValidSubset (k N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x, x ∈ S → x < N) ∧ APFree (listMem S) k

/-- Monotonicity of `APFree` under subset inclusion. -/
theorem apFree_mono {A B : Nat → Prop} {k : Nat}
    (hB : APFree B k) (hsub : ∀ x, A x → B x) : APFree A k := by
  intro ⟨a, d, hd, h⟩
  exact hB ⟨a, d, hd, fun i hi => hsub _ (h i hi)⟩

/-- Monotonicity of `APFree` in progression length `k ≤ l`. -/
theorem apFree_length_mono {A : Nat → Prop} {k l : Nat}
    (hA : APFree A k) (hkl : k ≤ l) : APFree A l := by
  intro ⟨a, d, hd, h⟩
  exact hA ⟨a, d, hd, fun i hi => h i (Nat.lt_of_lt_of_le hi hkl)⟩

/-- Valid subsets in `[0, M)` remain valid in `[0, N)` when `M ≤ N` (monotonicity). -/
theorem validSubset_mono_N {k M N : Nat} {S : List Nat}
    (hS : ValidSubset k M S) (hMN : M ≤ N) : ValidSubset k N S :=
  ⟨hS.1, fun x hx => Nat.lt_of_lt_of_le (hS.2.1 x hx) hMN, hS.2.2⟩

/-- Valid `k`-AP-free subsets remain valid `l`-AP-free when `k ≤ l`. -/
theorem validSubset_mono_k {k l N : Nat} {S : List Nat}
    (hS : ValidSubset k N S) (hkl : k ≤ l) : ValidSubset l N S :=
  ⟨hS.1, hS.2.1, apFree_length_mono hS.2.2 hkl⟩

/-- Constructive length bound for Nodup lists contained in another list (zero Classical.choice!). -/
def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => if b == a then bs else b :: eraseNat a bs

theorem mem_eraseNat_of_ne {a x : Nat} {L : List Nat} (hne : x ≠ a) (hx : x ∈ L) :
    x ∈ eraseNat a L := by
  induction L with
  | nil => cases hx
  | cons b bs ih =>
    simp only [eraseNat]
    cases List.mem_cons.mp hx with
    | inl hxb =>
      subst hxb
      have hbeq : (x == a) = false := beq_false_of_ne hne
      simp [hbeq]
    | inr hxbs =>
      cases hb : (b == a) with
      | true => exact hxbs
      | false => exact List.mem_cons_of_mem b (ih hxbs)

theorem length_eraseNat_of_mem {a : Nat} {L : List Nat} (ha : a ∈ L) :
    (eraseNat a L).length + 1 = L.length := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    simp only [eraseNat]
    cases List.mem_cons.mp ha with
    | inl hab =>
      subst hab
      simp
    | inr habs =>
      cases hb : (b == a) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := ih habs
        omega

theorem nodup_subset_length_le :
    ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x, x ∈ L1 → x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, L2, hnodup, hsub => by
    have hnotmem : a ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_in : a ∈ L2 := hsub a (by simp)
    have hsub_erase : ∀ x, x ∈ rest → x ∈ eraseNat a L2 := by
      intro x hx
      have hne : x ≠ a := fun h => hnotmem (h ▸ hx)
      exact mem_eraseNat_of_ne hne (hsub x (by simp [hx]))
    have hih := nodup_subset_length_le rest (eraseNat a L2) hnodup_rest hsub_erase
    have herase_len : (eraseNat a L2).length + 1 = L2.length := length_eraseNat_of_mem ha_in
    simp only [List.length_cons]
    omega

/-- Constructive `Nodup` preservation under `List.filter`. -/
theorem nodup_filter (p : Nat → Bool) {L : List Nat} (h : L.Nodup) : (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : a ∉ tl := (List.nodup_cons.mp h).1
    have htl : tl.Nodup := (List.nodup_cons.mp h).2
    simp only [List.filter_cons]
    split
    · refine List.nodup_cons.mpr ⟨?_, ih htl⟩
      intro hmem
      exact ha (List.mem_filter.mp hmem).1
    · exact ih htl

/-- Constructive `Nodup` preservation under injective-on-list `List.map`. -/
theorem nodup_map_on {f : Nat → Nat} {L : List Nat}
    (hinj : ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y → x = y)
    (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : a ∉ tl := (List.nodup_cons.mp h).1
    have htl : tl.Nodup := (List.nodup_cons.mp h).2
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])) htl⟩
    intro hmem
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hmem
    have hba : b = a := hinj b (by simp [hb]) a (by simp) hfab
    exact ha (hba ▸ hb)

/-- Splitting a valid subset `S ⊆ [0, M + N)` into its left part `< M` and shifted right part `< N`
    proves subadditivity: `S.length = left.length + right.length`, with `ValidSubset k M left`
    and `ValidSubset k N right`. -/
theorem validSubset_split_subadditive {k M N : Nat} {S : List Nat}
    (hS : ValidSubset k (M + N) S) :
    ∃ (L R : List Nat), ValidSubset k M L ∧ ValidSubset k N R ∧ S.length = L.length + R.length := by
  let L := S.filter (fun x => decide (x < M))
  let Rraw := S.filter (fun x => decide (M ≤ x))
  let R := Rraw.map (fun x => x - M)
  have hL_nodup : L.Nodup := nodup_filter _ hS.1
  have hRraw_nodup : Rraw.Nodup := nodup_filter _ hS.1
  have hL_bound : ∀ x, x ∈ L → x < M := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hL_apfree : APFree (listMem L) k :=
    apFree_mono hS.2.2 (fun x hx => (List.mem_filter.mp hx).1)
  have hR_nodup : R.Nodup := by
    refine nodup_map_on ?_ hRraw_nodup
    intro x hx y hy hxy
    have hxM : M ≤ x := of_decide_eq_true (List.mem_filter.mp hx).2
    have hyM : M ≤ y := of_decide_eq_true (List.mem_filter.mp hy).2
    omega
  have hR_bound : ∀ y, y ∈ R → y < N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxS : x ∈ S := (List.mem_filter.mp hx).1
    have hxM : M ≤ x := of_decide_eq_true (List.mem_filter.mp hx).2
    have hxMN : x < M + N := hS.2.1 x hxS
    omega
  have hR_apfree : APFree (listMem R) k := by
    intro ⟨a, d, hd, h⟩
    refine hS.2.2 ⟨a + M, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp (h i hi)
    have hxS : x ∈ S := (List.mem_filter.mp hx).1
    have hxM : M ≤ x := of_decide_eq_true (List.mem_filter.mp hx).2
    have heq : a + M + i * d = x := by omega
    rw [heq]
    exact hxS
  have hlen_split : ∀ (xs : List Nat),
      xs.length = (xs.filter (fun x => decide (x < M))).length +
                  (xs.filter (fun x => decide (M ≤ x))).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a tl ih =>
      by_cases hlt : a < M
      · have hge : ¬ (M ≤ a) := by omega
        simp [hlt, hge]
        omega
      · have hge : M ≤ a := by omega
        simp [hlt, hge]
        omega
  refine ⟨L, R, ⟨hL_nodup, hL_bound, hL_apfree⟩, ⟨hR_nodup, hR_bound, hR_apfree⟩, ?_⟩
  simp only [R, List.length_map]
  exact hlen_split S

/-- 1-Lipschitz corollary: any valid subset of `[0, N + 1)` splits into a valid subset of `[0, N)`
    plus at most 1 element (`S.length ≤ L.length + 1`). -/
theorem validSubset_lipschitz_one {k N : Nat} {S : List Nat}
    (hS : ValidSubset k (N + 1) S) :
    ∃ L : List Nat, ValidSubset k N L ∧ S.length ≤ L.length + 1 := by
  obtain ⟨L, R, hL, hR, hlen⟩ := validSubset_split_subadditive hS
  have hR_le_one : R.length ≤ 1 := by
    have hsub : ∀ x, x ∈ R → x ∈ [0] := by
      intro x hx
      have hxlt : x < 1 := hR.2.1 x hx
      have hx0 : x = 0 := by omega
      simp [hx0]
    exact nodup_subset_length_le R [0] hR.1 hsub
  exact ⟨L, hL, by omega⟩

/-- Uniqueness of base-`2m` decomposition when low digit `< m`. -/
theorem carryFree_decomp_unique {m a1 b1 a2 b2 : Nat}
    (ha1 : a1 < m) (ha2 : a2 < m) (heq : a1 + 2 * m * b1 = a2 + 2 * m * b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hb : b1 = b2 := by
    by_cases hlt : b1 < b2
    · have h1 : 2 * m * (b1 + 1) ≤ 2 * m * b2 := Nat.mul_le_mul_left (2 * m) hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · by_cases hgt : b2 < b1
      · have h1 : 2 * m * (b2 + 1) ≤ 2 * m * b1 := Nat.mul_le_mul_left (2 * m) hgt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      · omega
  subst hb
  exact ⟨by omega, rfl⟩

/-- No-carry 3-term arithmetic lemma across guard width `2m`. -/
theorem carryFree_three_step {m a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 < m) (h1 : a1 < m) (h2 : a2 < m)
    (heq : (a2 + 2 * m * b2) + (a0 + 2 * m * b0) = 2 * (a1 + 2 * m * b1)) :
    a2 + a0 = 2 * a1 ∧ b2 + b0 = 2 * b1 := by
  have hmul2 : ∀ x : Nat, 2 * m * (2 * x) = 2 * (2 * m * x) := fun x => by ac_rfl
  have hb : b2 + b0 = 2 * b1 := by
    by_cases hlt : b2 + b0 < 2 * b1
    · have hle : 2 * m * (b2 + b0 + 1) ≤ 2 * m * (2 * b1) := Nat.mul_le_mul_left (2 * m) hlt
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hmul2] at hle
      omega
    · by_cases hgt : 2 * b1 < b2 + b0
      · have hle : 2 * m * (2 * b1 + 1) ≤ 2 * m * (b2 + b0) := Nat.mul_le_mul_left (2 * m) hgt
        rw [Nat.mul_add, Nat.mul_one, hmul2, Nat.mul_add] at hle
        omega
      · omega
  have hdist : 2 * m * b2 + 2 * m * b0 = 2 * (2 * m * b1) := by
    calc
      2 * m * b2 + 2 * m * b0 = 2 * m * (b2 + b0) := (Nat.mul_add (2 * m) b2 b0).symm
      _ = 2 * m * (2 * b1) := by rw [hb]
      _ = 2 * (2 * m * b1) := hmul2 b1
  exact ⟨by omega, hb⟩

/-- Pairwise induction for constant second differences (increasing case). -/
private theorem linear_pair_inc (f : Nat → Nat) (k : Nat)
    (h2 : ∀ i, i + 2 < k → f (i + 2) + f i = 2 * f (i + 1))
    (h01 : f 0 ≤ f 1) :
    ∀ i, (i < k → f i = f 0 + i * (f 1 - f 0)) ∧
         (i + 1 < k → f (i + 1) = f 0 + (i + 1) * (f 1 - f 0)) := by
  intro i
  induction i with
  | zero =>
    constructor
    · intro _; simp
    · intro _; simp; omega
  | succ n ih =>
    constructor
    · exact ih.2
    · intro hlt
      have hrec : f (n + 1 + 1) + f n = 2 * f (n + 1) := h2 n hlt
      have h0 := ih.1 (by omega)
      have h1 := ih.2 (by omega)
      have hs1 : (n + 1) * (f 1 - f 0) = n * (f 1 - f 0) + (f 1 - f 0) := Nat.succ_mul n _
      have hs2 : (n + 1 + 1) * (f 1 - f 0) = (n + 1) * (f 1 - f 0) + (f 1 - f 0) := Nat.succ_mul (n + 1) _
      omega

/-- Pairwise induction for constant second differences (decreasing case). -/
private theorem linear_pair_dec (f : Nat → Nat) (k : Nat)
    (h2 : ∀ i, i + 2 < k → f (i + 2) + f i = 2 * f (i + 1))
    (h10 : f 1 ≤ f 0) :
    ∀ i, (i < k → f i + i * (f 0 - f 1) = f 0) ∧
         (i + 1 < k → f (i + 1) + (i + 1) * (f 0 - f 1) = f 0) := by
  intro i
  induction i with
  | zero =>
    constructor
    · intro _; simp
    · intro _; simp; omega
  | succ n ih =>
    constructor
    · exact ih.2
    · intro hlt
      have hrec : f (n + 1 + 1) + f n = 2 * f (n + 1) := h2 n hlt
      have h0 := ih.1 (by omega)
      have h1 := ih.2 (by omega)
      have hs1 : (n + 1) * (f 0 - f 1) = n * (f 0 - f 1) + (f 0 - f 1) := Nat.succ_mul n _
      have hs2 : (n + 1 + 1) * (f 0 - f 1) = (n + 1) * (f 0 - f 1) + (f 0 - f 1) := Nat.succ_mul (n + 1) _
      omega

/-- Constructive carry-free product list `A + 2m * B` as a finite list of `Nat`. -/
def carryFreeList (m : Nat) (A B : List Nat) : List Nat :=
  B.flatMap (fun b => A.map (fun a => a + 2 * m * b))

/-- Exact length of `carryFreeList m A B` equals `A.length * B.length`. -/
theorem carryFreeList_length (m : Nat) (A B : List Nat) :
    (carryFreeList m A B).length = A.length * B.length := by
  unfold carryFreeList
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

/-- Membership characterization for `carryFreeList m A B`. -/
theorem mem_carryFreeList {m : Nat} {A B : List Nat} {x : Nat} :
    x ∈ carryFreeList m A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ x = a + 2 * m * b := by
  unfold carryFreeList
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, hb, a, ha, rfl⟩

/-- `Nodup` preservation for `carryFreeList m A B`. -/
theorem carryFreeList_nodup {m : Nat} {A B : List Nat}
    (hA_nd : A.Nodup) (hA_lt : ∀ a, a ∈ A → a < m) (hB_nd : B.Nodup) :
    (carryFreeList m A B).Nodup := by
  unfold carryFreeList
  induction B with
  | nil => simp
  | cons b bs ih =>
    have hb_not : b ∉ bs := (List.nodup_cons.mp hB_nd).1
    have hbs_nd : bs.Nodup := (List.nodup_cons.mp hB_nd).2
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hbs_nd, ?_⟩
    · refine nodup_map_on ?_ hA_nd
      intro a1 _ a2 _ heq
      omega
    · intro x hx1 y hy2 hxy
      subst hxy
      obtain ⟨a1, ha1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨b2, hb2, hmap⟩ := List.mem_flatMap.mp hy2
      obtain ⟨a2, ha2, heq⟩ := List.mem_map.mp hmap
      have ⟨_, hbeq⟩ := carryFree_decomp_unique (hA_lt a1 ha1) (hA_lt a2 ha2) heq.symm
      exact hb_not (hbeq ▸ hb2)

/-- **Carry-Free Supermultiplicative Product Theorem (Zero `Classical.choice`!)**:
    For every `k ≥ 3`, `m ≥ 1`, `v ≥ 1`, if `A ⊆ [0, m)` and `B ⊆ [0, v)` are `k`-AP-free,
    then `A + 2m * B` is a valid `k`-AP-free subset of `[0, 2 * m * v)` of exact cardinality
    `A.length * B.length`. -/
theorem carryFree_product_valid {k m v : Nat} {A B : List Nat}
    (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hA : ValidSubset k m A) (hB : ValidSubset k v B) :
    ValidSubset k (2 * m * v) (carryFreeList m A B) ∧
    (carryFreeList m A B).length = A.length * B.length := by
  refine ⟨⟨carryFreeList_nodup hA.1 hA.2.1 hB.1, ?_, ?_⟩, carryFreeList_length m A B⟩
  · intro x hx
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_carryFreeList.mp hx
    have ha_lt : a < m := hA.2.1 a ha
    have hb_lt : b < v := hB.2.1 b hb
    have hmul : 2 * m * (b + 1) ≤ 2 * m * v := Nat.mul_le_mul_left (2 * m) hb_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · -- Constructive extraction using `% (2*m)` and `/ (2*m)` — ZERO Classical.choice!
    intro ⟨start, step, hstep, hprog⟩
    let f : Nat → Nat := fun i => (start + i * step) % (2 * m)
    let g : Nat → Nat := fun i => (start + i * step) / (2 * m)
    have hfg : ∀ i, i < k → f i < m ∧ f i ∈ A ∧ g i ∈ B ∧ start + i * step = f i + 2 * m * g i := by
      intro i hi
      obtain ⟨ai, bi, hai, hbi, heq⟩ := mem_carryFreeList.mp (hprog i hi)
      have hai_lt : ai < m := hA.2.1 ai hai
      have hmod : (ai + 2 * m * bi) % (2 * m) = ai := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (ai + 2 * m * bi) / (2 * m) = bi := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hfi : f i = ai := by simp only [f, heq, hmod]
      have hgi : g i = bi := by simp only [g, heq, hdiv]
      rw [hfi, hgi]
      exact ⟨hai_lt, hai, hbi, heq⟩
    have h2 : ∀ i, i + 2 < k → f (i + 2) + f i = 2 * f (i + 1) ∧ g (i + 2) + g i = 2 * g (i + 1) := by
      intro i hi
      have h0 := hfg i (by omega)
      have h1 := hfg (i + 1) (by omega)
      have h2' := hfg (i + 2) (by omega)
      have hlin : (start + (i + 2) * step) + (start + i * step) = 2 * (start + (i + 1) * step) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]
        omega
      rw [h2'.2.2.2, h0.2.2.2, h1.2.2.2] at hlin
      exact carryFree_three_step h0.1 h1.1 h2'.1 hlin
    have hf2 : ∀ i, i + 2 < k → f (i + 2) + f i = 2 * f (i + 1) := fun i hi => (h2 i hi).1
    have hg2 : ∀ i, i + 2 < k → g (i + 2) + g i = 2 * g (i + 1) := fun i hi => (h2 i hi).2
    -- Prove f 0 = f 1 (otherwise f forms a nontrivial increasing or decreasing k-AP in A!)
    have hf_const : f 0 = f 1 := by
      by_cases hlt : f 0 < f 1
      · have hinc := linear_pair_inc f k hf2 (by omega)
        exfalso
        refine hA.2.2 ⟨f 0, f 1 - f 0, by omega, fun i hi => ?_⟩
        rw [← (hinc i).1 hi]
        exact (hfg i hi).2.1
      · by_cases hgt : f 1 < f 0
        · have hdec := linear_pair_dec f k hf2 (by omega)
          exfalso
          -- Reverse progression: start at f (k - 1), step = f 0 - f 1 > 0
          refine hA.2.2 ⟨f (k - 1), f 0 - f 1, by omega, fun i hi => ?_⟩
          have hlast := (hdec (k - 1)).1 (by omega)
          have hrev := (hdec (k - 1 - i)).1 (by omega)
          have hidx_eq : f (k - 1) + i * (f 0 - f 1) = f (k - 1 - i) := by
            have hmul_sub : (k - 1 - i) * (f 0 - f 1) + i * (f 0 - f 1) = (k - 1) * (f 0 - f 1) := by
              rw [← Nat.add_mul]
              congr 1
              omega
            omega
          rw [hidx_eq]
          exact (hfg (k - 1 - i) (by omega)).2.1
        · omega
    -- Since f 0 = f 1, f is constant on all i < k, hence g is strictly increasing k-AP in B!
    have hf_all : ∀ i, i < k → f i = f 0 := by
      intro i hi
      have hinc := (linear_pair_inc f k hf2 (by omega) i).1 hi
      rw [← hf_const, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hinc
      exact hinc
    have h0 := hfg 0 (by omega)
    have h1 := hfg 1 (by omega)
    have hg01 : g 0 < g 1 := by
      have heq0 := h0.2.2.2
      have heq1 := h1.2.2.2
      rw [hf_const] at heq0
      have hdiff : 2 * m * g 0 < 2 * m * g 1 := by
        simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at heq0 heq1
        omega
      by_cases hle : g 1 ≤ g 0
      · have := Nat.mul_le_mul_left (2 * m) hle
        omega
      · omega
    have hg_inc := linear_pair_inc g k hg2 (by omega)
    refine hB.2.2 ⟨g 0, g 1 - g 0, by omega, fun i hi => ?_⟩
    rw [← (hg_inc i).1 hi]
    exact (hfg i hi).2.2.1

end Neon4Erdos142
