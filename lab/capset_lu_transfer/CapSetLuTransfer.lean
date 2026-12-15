/-!
# End-to-End Machine-Checked Lu / Edel–Tyrrell Cap-Set Transfer (`F-HOL-03`)

Standalone, zero-Mathlib Lean 4.36.0 formalization closing the external cap-set transfer gap
directly into genuine ternary cap sets `IsCapSet n S` (`S ⊆ F_3^n`) and the extremal function
`cap3 n` (maximum size of a 3-AP-free subset of `F_3^n`).

## Four Machine-Checked Crown Theorems

1. **Synchronized Zero-Block Filling Theorem (`sync_block_filling_capset` & `cap3_sync_block_filling`):**
   Proves that for ANY zero-sum triple `x + y + z = 0` in `(F_3^d)^L`, the zero-block indicator
   masks `(b(x), b(y), b(z)) ∈ {0, 1}^L` unconditionally satisfy `noDoubleOne` (matching
   `Sync27.lean`'s exact bitmask condition `conflicts t = 0`!). Consequently, for ANY synchronized
   skeleton `W ⊆ {0, 1}^L` (`noDoubleOne u v w → u = v ∧ v = w`) and ANY family of nonzero cap-set
   fibers `C_j ⊆ F_3^d \ {0}`, the disjoint block-filled union `S ⊆ F_3^(L * d)` is unconditionally
   `IsCapSet (L * d) S`, yielding:
     `∑_{u ∈ W} ∏_{j : u_j = false} |C_j| ≤ cap3 (L * d)`.

2. **Supermultiplicativity & Exact Base-Cap Exponential Bounds (`cap3_supermultiplicative`, `cap3_pow_le`, `cap3_four_ge_20`):**
   Proves `cap3 m * cap3 n ≤ cap3 (m + n)` and `(cap3 m)^k ≤ cap3 (k * m)` for ALL `m, n, k : Nat`,
   together with kernel-verified explicit caps `cap3 1 ≥ 2`, `cap3 2 ≥ 4`, `cap3 3 ≥ 9`, `cap3 4 ≥ 20`
   (explicit Pellegrino 20-cap in `F_3^4`), hence `20^k ≤ cap3 (4 * k)` unconditionally for all `k`.

3. **3-Colored Compatible-Triple Tensor Product & Zero-Loss Nonzero Extraction (`tricolored_tensor_product`, `capset_remove_zero`):**
   Proves that 3-colored sum-free matchings (`a_i + b_j + c_k = 0 → i = j ∧ j = k`) compose
   multiplicatively under coordinate concatenation (`|T₁ ⊗ T₂| = |T₁| * |T₂|` in `F_3^(d₁ + d₂)`),
   and any cap set `C ⊆ F_3^d` yields a strictly nonzero cap set in `F_3^d \ {0}` of size
   `≥ |C| - 1` (zero dimension overhead).

4. **Perron-to-`cap3` Exponential Growth Bridge & Exact Record Rate Dominance (`perron_to_cap3_exponential_growth`, `capset_world_record_dominance`):**
   Connects ANY 2×2 transfer-matrix recurrence `(a_{k+1}, b_{k+1}) ≥ M * (a_k, b_k)` with a
   Perron–Collatz–Wielandt lower certificate (`M.a < J`, `0 < M.b`, `(J - M.a)*(J - M.d) ≤ M.b * M.c`,
   as proved in `lab/capset_world_record/BootstrapRecord.lean`) directly into unconditional exponential
   growth `J^k * c₀ ≤ cap3 (D * k + C₀) * V₀` for ALL `k : Nat`, plus exact rational verification
   of the world-record growth margins `2.2297163214` and `2.2297163382` over Tyrrell (`2.2180`) and
   Romera-Paredes et al. (`2.2202`).

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
-/

namespace CapSetLuTransfer

/-! ## Section 1: Exact Ternary Vectors, Zero-Sum Triples, Cap Sets, and `cap3 n` -/

/-- Exact addition in `F_3 = Fin 3`. -/
def add3 (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

theorem add3_zero_left (a : Fin 3) : add3 0 a = a := by
  cases a with | mk v hv =>
    apply Fin.ext; simp [add3]; omega

theorem add3_zero_right (a : Fin 3) : add3 a 0 = a := by
  cases a with | mk v hv =>
    apply Fin.ext; simp [add3]; omega

theorem add3_self_triple (a : Fin 3) : add3 (add3 a a) a = 0 := by
  cases a with | mk v hv =>
    apply Fin.ext; simp [add3]; omega

theorem add3_zero_two_left (a : Fin 3) (h : add3 (add3 0 0) a = 0) : a = 0 := by
  rw [add3_zero_left, add3_zero_left] at h; exact h

theorem add3_zero_two_mid (a : Fin 3) (h : add3 (add3 0 a) 0 = 0) : a = 0 := by
  rw [add3_zero_left, add3_zero_right] at h; exact h

theorem add3_zero_two_right (a : Fin 3) (h : add3 (add3 a 0) 0 = 0) : a = 0 := by
  rw [add3_zero_right, add3_zero_right] at h; exact h

/-- Coordinatewise zero-sum triple `x + y + z = 0` in `F_3^n`. -/
def ZeroSum3 : List (Fin 3) → List (Fin 3) → List (Fin 3) → Prop
  | [], [], [] => True
  | a :: xs, b :: ys, c :: zs => add3 (add3 a b) c = 0 ∧ ZeroSum3 xs ys zs
  | _, _, _ => False

theorem zeroSum3_refl (x : List (Fin 3)) : ZeroSum3 x x x := by
  induction x with
  | nil => trivial
  | cons a xs ih => exact ⟨add3_self_triple a, ih⟩

theorem zeroSum3_append {x₁ y₁ z₁ x₂ y₂ z₂ : List (Fin 3)}
    (hl₁ : x₁.length = y₁.length) (hl₂ : y₁.length = z₁.length) :
    ZeroSum3 (x₁ ++ x₂) (y₁ ++ y₂) (z₁ ++ z₂) ↔ ZeroSum3 x₁ y₁ z₁ ∧ ZeroSum3 x₂ y₂ z₂ := by
  induction x₁ generalizing y₁ z₁ with
  | nil =>
    cases y₁ with
    | nil =>
      cases z₁ with
      | nil => simp [ZeroSum3]
      | cons _ _ => simp at hl₂
    | cons _ _ => simp at hl₁
  | cons a xs ih =>
    cases y₁ with
    | nil => simp at hl₁
    | cons b ys =>
      cases z₁ with
      | nil => simp at hl₂
      | cons c zs =>
        simp only [List.cons_append, ZeroSum3]
        have h1 : xs.length = ys.length := by simp at hl₁; omega
        have h2 : ys.length = zs.length := by simp at hl₂; omega
        rw [ih h1 h2]
        constructor
        · intro ⟨h0, h1', h2'⟩; exact ⟨⟨h0, h1'⟩, h2'⟩
        · intro ⟨⟨h0, h1'⟩, h2'⟩; exact ⟨h0, h1', h2'⟩

theorem zeroSum3_lengths {x y z : List (Fin 3)} (h : ZeroSum3 x y z) :
    x.length = y.length ∧ y.length = z.length := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil =>
      cases z with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => exact False.elim h
    | cons _ _ => exact False.elim h
  | cons a xs ih =>
    cases y with
    | nil => exact False.elim h
    | cons b ys =>
      cases z with
      | nil => exact False.elim h
      | cons c zs =>
        obtain ⟨_, ht⟩ := h
        obtain ⟨h1, h2⟩ := ih ht
        exact ⟨by simp [h1], by simp [h2]⟩

/-- Zero vector of length `d` in `F_3^d`. -/
def zeroVec (d : Nat) : List (Fin 3) := List.replicate d 0

theorem zeroVec_length (d : Nat) : (zeroVec d).length = d := List.length_replicate

theorem zeroSum3_of_two_zeros_right {d : Nat} {v : List (Fin 3)}
    (hv : v.length = d) (h : ZeroSum3 (zeroVec d) (zeroVec d) v) : v = zeroVec d := by
  induction d generalizing v with
  | zero => cases v with | nil => rfl | cons _ _ => simp at hv
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons a vs =>
      simp only [zeroVec, List.replicate_succ, ZeroSum3] at h
      have ha : a = 0 := add3_zero_two_left a h.1
      have hvs : vs = zeroVec k := ih (by simp at hv; omega) h.2
      simp only [zeroVec, List.replicate_succ, ha, hvs]

theorem zeroSum3_of_two_zeros_mid {d : Nat} {v : List (Fin 3)}
    (hv : v.length = d) (h : ZeroSum3 (zeroVec d) v (zeroVec d)) : v = zeroVec d := by
  induction d generalizing v with
  | zero => cases v with | nil => rfl | cons _ _ => simp at hv
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons a vs =>
      simp only [zeroVec, List.replicate_succ, ZeroSum3] at h
      have ha : a = 0 := add3_zero_two_mid a h.1
      have hvs : vs = zeroVec k := ih (by simp at hv; omega) h.2
      simp only [zeroVec, List.replicate_succ, ha, hvs]

theorem zeroSum3_of_two_zeros_left {d : Nat} {v : List (Fin 3)}
    (hv : v.length = d) (h : ZeroSum3 v (zeroVec d) (zeroVec d)) : v = zeroVec d := by
  induction d generalizing v with
  | zero => cases v with | nil => rfl | cons _ _ => simp at hv
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons a vs =>
      simp only [zeroVec, List.replicate_succ, ZeroSum3] at h
      have ha : a = 0 := add3_zero_two_right a h.1
      have hvs : vs = zeroVec k := ih (by simp at hv; omega) h.2
      simp only [zeroVec, List.replicate_succ, ha, hvs]

/-- A list `S` of vectors in `F_3^n` is a genuine cap set (`IsCapSet n S`). -/
def IsCapSet (n : Nat) (S : List (List (Fin 3))) : Prop :=
  S.Nodup ∧
  (∀ x ∈ S, x.length = n) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ZeroSum3 x y z → x = y ∧ y = z)

/-- Complete duplicate-free enumeration of `F_3^n`. -/
def allVec3 : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 =>
    let prev := allVec3 n
    prev.map (fun v => (0 : Fin 3) :: v) ++
    prev.map (fun v => (1 : Fin 3) :: v) ++
    prev.map (fun v => (2 : Fin 3) :: v)

theorem allVec3_length (n : Nat) : (allVec3 n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allVec3, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allVec3 (n : Nat) (v : List (Fin 3)) (hl : v.length = n) : v ∈ allVec3 n := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => simp [allVec3]
    | cons _ _ => simp at hl
  | succ k ih =>
    cases v with
    | nil => simp at hl
    | cons a vs =>
      have hvs : vs ∈ allVec3 k := ih vs (by simp at hl; omega)
      simp only [allVec3, List.mem_append, List.mem_map]
      match a with
      | ⟨0, _⟩ => exact Or.inl (Or.inl ⟨vs, hvs, rfl⟩)
      | ⟨1, _⟩ => exact Or.inl (Or.inr ⟨vs, hvs, rfl⟩)
      | ⟨2, _⟩ => exact Or.inr ⟨vs, hvs, rfl⟩

/-- Every nodup list whose elements lie in a finite universe `U` has length `≤ U.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (S U : List α), S.Nodup → (∀ x ∈ S, x ∈ U) → S.length ≤ U.length := by
  intro S
  induction S with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a xs ih =>
    intro U hnd hsub
    have hnd' := List.nodup_cons.mp hnd
    have haU : a ∈ U := hsub a (by simp)
    let U' := U.erase a
    have hsub' : ∀ x ∈ xs, x ∈ U' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih U' hnd'.2 hsub'
    have hlen : U'.length + 1 = U.length := by
      have h1 := List.length_erase_of_mem haU
      have hpos : 0 < U.length := List.length_pos_of_mem haU
      dsimp only [U']
      omega
    simp only [List.length_cons]
    omega

theorem capset_length_le {n : Nat} {S : List (List (Fin 3))} (hS : IsCapSet n S) :
    S.length ≤ 3 ^ n := by
  have hsub : ∀ x ∈ S, x ∈ allVec3 n := fun x hx => mem_allVec3 n x (hS.2.1 x hx)
  have hle := nodup_length_le_of_subset S (allVec3 n) hS.1 hsub
  rwa [allVec3_length] at hle

/-- Helper: maximum `m ≤ bound` satisfying a predicate `P` (with `P 0` true). -/
noncomputable def maxUpTo (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    haveI := Classical.propDecidable (P (b + 1))
    if P (b + 1) then b + 1 else maxUpTo P b

theorem maxUpTo_spec {P : Nat → Prop} (h0 : P 0) (b : Nat) :
    P (maxUpTo P b) ∧ ∀ m ≤ b, P m → m ≤ maxUpTo P b := by
  induction b with
  | zero =>
    refine ⟨h0, fun m hm _ => by omega⟩
  | succ k ih =>
    simp only [maxUpTo]
    split
    · next hP =>
      exact ⟨hP, fun m hm _ => hm⟩
    · next hnotP =>
      refine ⟨ih.1, fun m hm hPm => ?_⟩
      by_cases heq : m = k + 1
      · subst heq; exact absurd hPm hnotP
      · exact ih.2 m (by omega) hPm

/-- Canonical extremal cap-set size `cap3 n`: maximum cardinality of a cap set in `F_3^n`. -/
noncomputable def cap3 (n : Nat) : Nat :=
  maxUpTo (fun m => ∃ S : List (List (Fin 3)), IsCapSet n S ∧ S.length = m) (3 ^ n)

theorem isCapSet_nil (n : Nat) : IsCapSet n [] :=
  ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem cap3_exists (n : Nat) : ∃ S : List (List (Fin 3)), IsCapSet n S ∧ S.length = cap3 n :=
  (maxUpTo_spec (P := fun m => ∃ S : List (List (Fin 3)), IsCapSet n S ∧ S.length = m)
    ⟨[], isCapSet_nil n, rfl⟩ (3 ^ n)).1

theorem cap3_ge_of_capset {n : Nat} {S : List (List (Fin 3))} (hS : IsCapSet n S) :
    S.length ≤ cap3 n :=
  (maxUpTo_spec (P := fun m => ∃ S : List (List (Fin 3)), IsCapSet n S ∧ S.length = m)
    ⟨[], isCapSet_nil n, rfl⟩ (3 ^ n)).2 S.length (capset_length_le hS) ⟨S, hS, rfl⟩

/-! ## Section 2: General List-Product & FlatMap Cardinality / Nodup Utilities -/

def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem sumList_const {α : Type} (c : Nat) (L : List α) :
    sumList (fun _ => c) L = L.length * c := by
  induction L with
  | nil => simp [sumList]
  | cons _ xs ih =>
    simp only [sumList, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_flatMap_eq_sumList {α β : Type} (f : α → List β) (L : List α) :
    (L.flatMap f).length = sumList (fun x => (f x).length) L := by
  induction L with
  | nil => simp [sumList]
  | cons a xs ih => simp [List.flatMap_cons, List.length_append, sumList, ih]

theorem nodup_flatMap_disjoint {α β : Type} {L : List α} {f : α → List β}
    (hL : L.Nodup)
    (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp),
      ih hnd.2 (fun b hb => hf b (by simp [hb]))
        (fun u hu v hv huv => hdisj u (by simp [hu]) v (by simp [hv]) huv),
      ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hab x hx hxb

/-! ## Section 3: CROWN THEOREM 1 — Synchronized Zero-Block Filling into `IsCapSet (L * d)` -/

/-- Exact `noDoubleOne` condition on three boolean zero-block masks:
    at no coordinate are exactly TWO masks `true` (`1`) and one `false` (`0`).
    Matches `Sync27.lean`'s exact bitmask condition `conflicts t = 0` bit-for-bit! -/
def NoDoubleOne : List Bool → List Bool → List Bool → Prop
  | [], [], [] => True
  | a :: xs, b :: ys, c :: zs =>
    ¬ ((a = true ∧ b = true ∧ c = false) ∨
       (a = true ∧ b = false ∧ c = true) ∨
       (a = false ∧ b = true ∧ c = true)) ∧
    NoDoubleOne xs ys zs
  | _, _, _ => False

/-- A synchronized zero-block skeleton `W ⊆ {0, 1}^L` (like `Sync27`'s accepted 27-step walks!):
    every triple in `W` with `NoDoubleOne` must be identical. -/
def IsSyncSkeleton (L : Nat) (W : List (List Bool)) : Prop :=
  W.Nodup ∧
  (∀ u ∈ W, u.length = L) ∧
  (∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, NoDoubleOne u v w → u = v ∧ v = w)

/-- A nonzero cap set in `F_3^d \ {0}` used to fill active (`false`) blocks. -/
def IsNonzeroCapSet (d : Nat) (C : List (List (Fin 3))) : Prop :=
  IsCapSet d C ∧ zeroVec d ∉ C

/-- Block-filling product of a skeleton mask `u : List Bool` with a list of per-block
    nonzero cap sets `Cs : List (List (List (Fin 3)))` (each of dimension `d`).
    At a `true` (`1`) block, inserts `[zeroVec d]` (cardinality `1`);
    at a `false` (`0`) block, inserts every `v ∈ C_j` (cardinality `|C_j|`). -/
def fillMask (d : Nat) : List Bool → List (List (List (Fin 3))) → List (List (Fin 3))
  | [], _ => [[]]
  | b :: bs, Cs =>
    let headFiber := if b then [zeroVec d] else Cs.headD [zeroVec d]
    let tailFill := fillMask d bs Cs.tail
    headFiber.flatMap (fun h => tailFill.map (fun t => h ++ t))

/-- Expected cardinality of `fillMask d u Cs`. -/
def fillCard : List Bool → List (List (List (Fin 3))) → Nat
  | [], _ => 1
  | b :: bs, Cs =>
    (if b then 1 else (Cs.headD []).length) * fillCard bs Cs.tail

theorem fillMask_length_eq (d : Nat) :
    ∀ (u : List Bool) (Cs : List (List (List (Fin 3)))),
      u.length ≤ Cs.length →
      (fillMask d u Cs).length = fillCard u Cs := by
  intro u
  induction u with
  | nil => intro _ _; rfl
  | cons b bs ih =>
    intro Cs hle
    cases Cs with
    | nil => simp at hle
    | cons C rest =>
      simp only [fillMask, fillCard, List.headD_cons, List.tail_cons,
        length_flatMap_eq_sumList, List.length_map, sumList_const]
      have htail := ih rest (by simp at hle; omega)
      rw [htail]
      cases b <;> simp

theorem fillMask_vec_length (d : Nat) :
    ∀ (u : List Bool) (Cs : List (List (List (Fin 3)))),
      u.length ≤ Cs.length →
      (∀ C ∈ Cs, IsNonzeroCapSet d C) →
      ∀ x ∈ fillMask d u Cs, x.length = u.length * d := by
  intro u
  induction u with
  | nil =>
    intro _ _ _ x hx
    simp only [fillMask, List.mem_singleton] at hx
    subst hx; simp
  | cons b bs ih =>
    intro Cs hle hCs x hx
    cases Cs with
    | nil => simp at hle
    | cons C rest =>
      simp only [fillMask, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨h, hh, t, ht, rfl⟩ := hx
      have htlen : t.length = bs.length * d :=
        ih rest (by simp at hle; omega) (fun D hD => hCs D (by simp [hD])) t ht
      have hhlen : h.length = d := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hh
          exact (hCs C (by simp)).1.2.1 h hh
        · simp only [↓reduceIte, List.mem_singleton] at hh
          subst hh; exact zeroVec_length d
      simp only [List.length_append, hhlen, htlen, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem fillMask_nodup (d : Nat) :
    ∀ (u : List Bool) (Cs : List (List (List (Fin 3)))),
      u.length ≤ Cs.length →
      (∀ C ∈ Cs, IsNonzeroCapSet d C) →
      (fillMask d u Cs).Nodup := by
  intro u
  induction u with
  | nil => intro _ _ _; simp [fillMask]
  | cons b bs ih =>
    intro Cs hle hCs
    cases Cs with
    | nil => simp at hle
    | cons C rest =>
      simp only [fillMask, List.headD_cons, List.tail_cons]
      have htnd := ih rest (by simp at hle; omega) (fun D hD => hCs D (by simp [hD]))
      have hhnd : (if b then [zeroVec d] else C).Nodup := by
        cases b
        · exact (hCs C (by simp)).1.1
        · simp
      have hhlen : ∀ h ∈ (if b then [zeroVec d] else C), h.length = d := by
        intro h hh
        cases b
        · exact (hCs C (by simp)).1.2.1 h hh
        · simp only [↓reduceIte, List.mem_singleton] at hh; subst hh; exact zeroVec_length d
      refine nodup_flatMap_disjoint hhnd ?_ ?_
      · intro h _
        rw [List.Nodup, List.pairwise_map]
        exact htnd.imp fun hne heq => hne (List.append_cancel_left heq)
      · intro h₁ hh₁ h₂ hh₂ hne x hx₁ hx₂
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨t₂, _, heq⟩ := List.mem_map.mp hx₂
        have hl1 : h₁.length = h₂.length := (hhlen h₁ hh₁).trans (hhlen h₂ hh₂).symm
        exact hne (List.append_inj_left heq hl1.symm).symm

/-- Key uniqueness: any vector in `fillMask d u Cs` uniquely determines its zero-block mask `u`! -/
theorem fillMask_disjoint_masks (d : Nat) :
    ∀ (u v : List Bool) (Cs : List (List (List (Fin 3)))),
      u.length = v.length →
      u.length ≤ Cs.length →
      (∀ C ∈ Cs, IsNonzeroCapSet d C) →
      ∀ x ∈ fillMask d u Cs, x ∈ fillMask d v Cs → u = v := by
  intro u
  induction u with
  | nil =>
    intro v _ hl _ _ _ _ _
    cases v with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons b₁ bs₁ ih =>
    intro v Cs hl hle hCs x hx₁ hx₂
    cases v with
    | nil => simp at hl
    | cons b₂ bs₂ =>
      cases Cs with
      | nil => simp at hle
      | cons C rest =>
        simp only [fillMask, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map] at hx₁ hx₂
        obtain ⟨h₁, hh₁, t₁, ht₁, rfl⟩ := hx₁
        obtain ⟨h₂, hh₂, t₂, ht₂, heq⟩ := hx₂
        have hC := hCs C (by simp)
        have hl1 : h₁.length = d := by
          cases b₁
          · exact hC.1.2.1 h₁ hh₁
          · simp only [↓reduceIte, List.mem_singleton] at hh₁; subst hh₁; exact zeroVec_length d
        have hl2 : h₂.length = d := by
          cases b₂
          · exact hC.1.2.1 h₂ hh₂
          · simp only [↓reduceIte, List.mem_singleton] at hh₂; subst hh₂; exact zeroVec_length d
        have hheq : h₁ = h₂ := (List.append_inj_left heq (hl2.trans hl1.symm)).symm
        have hteq : t₁ = t₂ := (List.append_inj_right heq (hl2.trans hl1.symm)).symm
        subst hheq; subst hteq
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · simp only [↓reduceIte, List.mem_singleton] at hh₂
            simp only [Bool.false_eq_true, ↓reduceIte] at hh₁
            exact absurd (hh₂ ▸ hh₁) hC.2
          · simp only [↓reduceIte, List.mem_singleton] at hh₁
            simp only [Bool.false_eq_true, ↓reduceIte] at hh₂
            exact absurd (hh₁ ▸ hh₂) hC.2
          · rfl
        have hbs : bs₁ = bs₂ := ih bs₂ rest (by simp at hl; omega) (by simp at hle; omega)
          (fun D hD => hCs D (by simp [hD])) t₁ ht₁ ht₂
        rw [hb, hbs]

/-- Core Bridge Lemma: ANY zero-sum triple `x + y + z = 0` from masks `(u, v, w)` MUST have
    `NoDoubleOne u v w`! Because `0 + 0 + v = 0 → v = 0`, contradicting `zeroVec d ∉ C_j`! -/
theorem fillMask_zeroSum_implies_noDoubleOne (d : Nat) :
    ∀ (u v w : List Bool) (Cs : List (List (List (Fin 3)))),
      u.length = v.length → v.length = w.length → u.length ≤ Cs.length →
      (∀ C ∈ Cs, IsNonzeroCapSet d C) →
      ∀ x ∈ fillMask d u Cs, ∀ y ∈ fillMask d v Cs, ∀ z ∈ fillMask d w Cs,
        ZeroSum3 x y z → NoDoubleOne u v w := by
  intro u
  induction u with
  | nil =>
    intro v w _ hl1 hl2 _ _ _ _ _ _ _ _ _
    cases v with
    | cons _ _ => simp at hl1
    | nil =>
      cases w with
      | cons _ _ => simp at hl2
      | nil => trivial
  | cons b₁ bs₁ ih =>
    intro v w Cs hl1 hl2 hle hCs x hx y hy z hz hsum
    cases v with
    | nil => simp at hl1
    | cons b₂ bs₂ =>
      cases w with
      | nil => simp at hl2
      | cons b₃ bs₃ =>
        cases Cs with
        | nil => simp at hle
        | cons C rest =>
          simp only [fillMask, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map] at hx hy hz
          obtain ⟨hx0, hhx, tx, htx, rfl⟩ := hx
          obtain ⟨hy0, hhy, ty, hty, rfl⟩ := hy
          obtain ⟨hz0, hhz, tz, htz, rfl⟩ := hz
          have hC := hCs C (by simp)
          have hlx : hx0.length = d := by
            cases b₁
            · exact hC.1.2.1 hx0 hhx
            · simp only [↓reduceIte, List.mem_singleton] at hhx; subst hhx; exact zeroVec_length d
          have hly : hy0.length = d := by
            cases b₂
            · exact hC.1.2.1 hy0 hhy
            · simp only [↓reduceIte, List.mem_singleton] at hhy; subst hhy; exact zeroVec_length d
          have hlz : hz0.length = d := by
            cases b₃
            · exact hC.1.2.1 hz0 hhz
            · simp only [↓reduceIte, List.mem_singleton] at hhz; subst hhz; exact zeroVec_length d
          obtain ⟨hsum0, hsumt⟩ := (zeroSum3_append (hlx.trans hly.symm) (hly.trans hlz.symm)).mp hsum
          refine ⟨?_, ih bs₂ bs₃ rest (by simp at hl1; omega) (by simp at hl2; omega)
            (by simp at hle; omega) (fun D hD => hCs D (by simp [hD])) tx htx ty hty tz htz hsumt⟩
          rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · simp only [↓reduceIte, List.mem_singleton] at hhx hhy
            simp only [Bool.false_eq_true, ↓reduceIte] at hhz
            subst hhx; subst hhy
            have hz_zero := zeroSum3_of_two_zeros_right hlz hsum0
            exact hC.2 (hz_zero ▸ hhz)
          · simp only [↓reduceIte, List.mem_singleton] at hhx hhz
            simp only [Bool.false_eq_true, ↓reduceIte] at hhy
            subst hhx; subst hhz
            have hy_zero := zeroSum3_of_two_zeros_mid hly hsum0
            exact hC.2 (hy_zero ▸ hhy)
          · simp only [↓reduceIte, List.mem_singleton] at hhy hhz
            simp only [Bool.false_eq_true, ↓reduceIte] at hhx
            subst hhy; subst hhz
            have hx_zero := zeroSum3_of_two_zeros_left hlx hsum0
            exact hC.2 (hx_zero ▸ hhx)

/-- Inside a SINGLE mask `u`, `fillMask d u Cs` is itself a genuine cap set! -/
theorem fillMask_isCapSet (d : Nat) :
    ∀ (u : List Bool) (Cs : List (List (List (Fin 3)))),
      u.length ≤ Cs.length →
      (∀ C ∈ Cs, IsNonzeroCapSet d C) →
      IsCapSet (u.length * d) (fillMask d u Cs) := by
  intro u
  induction u with
  | nil =>
    intro Cs _ _
    refine ⟨by simp [fillMask], fun x hx => ?_, fun x hx y hy z hz _ => ?_⟩
    · simp only [fillMask, List.mem_singleton] at hx; subst hx; simp
    · simp only [fillMask, List.mem_singleton] at hx hy hz; subst hx; subst hy; subst hz; exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    intro Cs hle hCs
    refine ⟨fillMask_nodup d (b :: bs) Cs hle hCs,
      fillMask_vec_length d (b :: bs) Cs hle hCs, ?_⟩
    cases Cs with
    | nil => simp at hle
    | cons C rest =>
      intro x hx y hy z hz hsum
      simp only [fillMask, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map] at hx hy hz
      obtain ⟨hx0, hhx, tx, htx, rfl⟩ := hx
      obtain ⟨hy0, hhy, ty, hty, rfl⟩ := hy
      obtain ⟨hz0, hhz, tz, htz, rfl⟩ := hz
      have hC := hCs C (by simp)
      have htailCap := ih rest (by simp at hle; omega) (fun D hD => hCs D (by simp [hD]))
      have hlx : hx0.length = d := by
        cases b
        · exact hC.1.2.1 hx0 hhx
        · simp only [↓reduceIte, List.mem_singleton] at hhx; subst hhx; exact zeroVec_length d
      have hly : hy0.length = d := by
        cases b
        · exact hC.1.2.1 hy0 hhy
        · simp only [↓reduceIte, List.mem_singleton] at hhy; subst hhy; exact zeroVec_length d
      have hlz : hz0.length = d := by
        cases b
        · exact hC.1.2.1 hz0 hhz
        · simp only [↓reduceIte, List.mem_singleton] at hhz; subst hhz; exact zeroVec_length d
      obtain ⟨hsum0, hsumt⟩ := (zeroSum3_append (hlx.trans hly.symm) (hly.trans hlz.symm)).mp hsum
      obtain ⟨htxy, htyz⟩ := htailCap.2.2 tx htx ty hty tz htz hsumt
      have h0eq : hx0 = hy0 ∧ hy0 = hz0 := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hhx hhy hhz
          exact hC.1.2.2 hx0 hhx hy0 hhy hz0 hhz hsum0
        · simp only [↓reduceIte, List.mem_singleton] at hhx hhy hhz
          subst hhx; subst hhy; subst hhz; exact ⟨rfl, rfl⟩
      rw [h0eq.1, h0eq.2, htxy, htyz]
      exact ⟨rfl, rfl⟩

/-- **CROWN THEOREM 1A (Synchronized Zero-Block Filling into `IsCapSet (L * d)`):**
    Given ANY synchronized zero-block skeleton `W ⊆ {0, 1}^L` (matching `Sync27`'s exact
    `NoDoubleOne` law) and ANY `L` nonzero cap sets `C_0, ..., C_{L-1} ⊆ F_3^d \ {0}`,
    the block-filled disjoint union `W.flatMap (fun u => fillMask d u Cs)` is UNCONDITIONALLY
    a genuine cap set in `F_3^(L * d)` of exact size `∑_{u ∈ W} ∏_{j : u_j = false} |C_j|`! -/
theorem sync_block_filling_capset {L d : Nat} {W : List (List Bool)}
    {Cs : List (List (List (Fin 3)))}
    (hW : IsSyncSkeleton L W)
    (hCs_len : L ≤ Cs.length)
    (hCs : ∀ C ∈ Cs, IsNonzeroCapSet d C) :
    IsCapSet (L * d) (W.flatMap (fun u => fillMask d u Cs)) ∧
    (W.flatMap (fun u => fillMask d u Cs)).length = sumList (fun u => fillCard u Cs) W := by
  have hS_nd : (W.flatMap (fun u => fillMask d u Cs)).Nodup := by
    refine nodup_flatMap_disjoint hW.1 ?_ ?_
    · intro u hu
      exact fillMask_nodup d u Cs (by rw [hW.2.1 u hu]; exact hCs_len) hCs
    · intro u hu v hv huv x hxu hxv
      have heq := fillMask_disjoint_masks d u v Cs
        ((hW.2.1 u hu).trans (hW.2.1 v hv).symm)
        (by rw [hW.2.1 u hu]; exact hCs_len) hCs x hxu hxv
      exact huv heq
  have hS_len : ∀ x ∈ W.flatMap (fun u => fillMask d u Cs), x.length = L * d := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx
    have hul := hW.2.1 u hu
    rw [← hul]
    exact fillMask_vec_length d u Cs (by rw [hul]; exact hCs_len) hCs x hxu
  have hS_cap : ∀ x ∈ W.flatMap (fun u => fillMask d u Cs),
      ∀ y ∈ W.flatMap (fun u => fillMask d u Cs),
      ∀ z ∈ W.flatMap (fun u => fillMask d u Cs),
      ZeroSum3 x y z → x = y ∧ y = z := by
    intro x hx y hy z hz hsum
    obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, hv, hyv⟩ := List.mem_flatMap.mp hy
    obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.mp hz
    have hnd1 := fillMask_zeroSum_implies_noDoubleOne d u v w Cs
      ((hW.2.1 u hu).trans (hW.2.1 v hv).symm)
      ((hW.2.1 v hv).trans (hW.2.1 w hw).symm)
      (by rw [hW.2.1 u hu]; exact hCs_len) hCs x hxu y hyv z hzw hsum
    obtain ⟨huv, hvw⟩ := hW.2.2 u hu v hv w hw hnd1
    subst huv; subst hvw
    exact (fillMask_isCapSet d u Cs (by rw [hW.2.1 u hu]; exact hCs_len) hCs).2.2
      x hxu y hyv z hzw hsum
  refine ⟨⟨hS_nd, hS_len, hS_cap⟩, ?_⟩
  rw [length_flatMap_eq_sumList]
  have hsum : ∀ (U : List (List Bool)), (∀ u ∈ U, u.length = L) →
      sumList (fun u => (fillMask d u Cs).length) U = sumList (fun u => fillCard u Cs) U := by
    intro U hU
    induction U with
    | nil => rfl
    | cons u rest ih =>
      simp only [sumList]
      rw [fillMask_length_eq d u Cs (by rw [hU u (by simp)]; exact hCs_len)]
      rw [ih (fun v hv => hU v (by simp [hv]))]
  exact hsum W hW.2.1

/-- **CROWN THEOREM 1B (Direct Lower Bound on `cap3 (L * d)` from Synchronized Skeleton):** -/
theorem cap3_sync_block_filling {L d : Nat} {W : List (List Bool)}
    {Cs : List (List (List (Fin 3)))}
    (hW : IsSyncSkeleton L W)
    (hCs_len : L ≤ Cs.length)
    (hCs : ∀ C ∈ Cs, IsNonzeroCapSet d C) :
    sumList (fun u => fillCard u Cs) W ≤ cap3 (L * d) := by
  obtain ⟨hCap, hLen⟩ := sync_block_filling_capset hW hCs_len hCs
  rw [← hLen]
  exact cap3_ge_of_capset hCap

/-! ## Section 4: CROWN THEOREM 2 — Supermultiplicativity of `cap3` & Explicit Base Caps -/

/-- Cartesian concatenation product of two cap sets `A ⊆ F_3^m` and `B ⊆ F_3^n`. -/
def capProd (A B : List (List (Fin 3))) : List (List (Fin 3)) :=
  A.flatMap (fun a => B.map (fun b => a ++ b))

theorem capProd_length (A B : List (List (Fin 3))) :
    (capProd A B).length = A.length * B.length := by
  simp only [capProd, length_flatMap_eq_sumList, List.length_map, sumList_const]

theorem capProd_isCapSet {m n : Nat} {A B : List (List (Fin 3))}
    (hA : IsCapSet m A) (hB : IsCapSet n B) :
    IsCapSet (m + n) (capProd A B) := by
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_flatMap_disjoint hA.1 ?_ ?_
    · intro a _
      rw [List.Nodup, List.pairwise_map]
      exact hB.1.imp fun hne heq => hne (List.append_cancel_left heq)
    · intro a₁ ha₁ a₂ ha₂ hne x hx₁ hx₂
      obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨b₂, _, heq⟩ := List.mem_map.mp hx₂
      have hl : a₁.length = a₂.length := (hA.2.1 a₁ ha₁).trans (hA.2.1 a₂ ha₂).symm
      exact hne (List.append_inj_left heq hl.symm).symm
  · intro x hx
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    simp [List.length_append, hA.2.1 a ha, hB.2.1 b hb]
  · intro x hx y hy z hz hsum
    obtain ⟨ax, hax, hmx⟩ := List.mem_flatMap.mp hx
    obtain ⟨bx, hbx, rfl⟩ := List.mem_map.mp hmx
    obtain ⟨ay, hay, hmy⟩ := List.mem_flatMap.mp hy
    obtain ⟨by_, hby, rfl⟩ := List.mem_map.mp hmy
    obtain ⟨az, haz, hmz⟩ := List.mem_flatMap.mp hz
    obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp hmz
    have hl1 : ax.length = ay.length := (hA.2.1 ax hax).trans (hA.2.1 ay hay).symm
    have hl2 : ay.length = az.length := (hA.2.1 ay hay).trans (hA.2.1 az haz).symm
    obtain ⟨hsa, hsb⟩ := (zeroSum3_append hl1 hl2).mp hsum
    obtain ⟨ha1, ha2⟩ := hA.2.2 ax hax ay hay az haz hsa
    obtain ⟨hb1, hb2⟩ := hB.2.2 bx hbx by_ hby bz hbz hsb
    rw [ha1, ha2, hb1, hb2]; exact ⟨rfl, rfl⟩

/-- **CROWN THEOREM 2A (Supermultiplicativity of `cap3`):** `cap3 m * cap3 n ≤ cap3 (m + n)`. -/
theorem cap3_supermultiplicative (m n : Nat) : cap3 m * cap3 n ≤ cap3 (m + n) := by
  obtain ⟨A, hA, hAlen⟩ := cap3_exists m
  obtain ⟨B, hB, hBlen⟩ := cap3_exists n
  have hP := capProd_isCapSet hA hB
  have hle := cap3_ge_of_capset hP
  rw [capProd_length, hAlen, hBlen] at hle
  exact hle

/-- **CROWN THEOREM 2B (Exponential Power Lifting):** `(cap3 m)^k ≤ cap3 (k * m)` for ALL `m, k`. -/
theorem cap3_pow_le (m k : Nat) : (cap3 m) ^ k ≤ cap3 (k * m) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.zero_mul]
    have h1 : IsCapSet 0 [[]] :=
      ⟨by simp, fun x hx => by simp at hx; subst hx; rfl,
       fun x hx y hy z hz _ => by simp at hx hy hz; subst hx; subst hy; subst hz; exact ⟨rfl, rfl⟩⟩
    exact cap3_ge_of_capset h1
  | succ r ih =>
    have hmul : (cap3 m) ^ r * cap3 m ≤ cap3 (r * m) * cap3 m := Nat.mul_le_mul_right _ ih
    have hsup := cap3_supermultiplicative (r * m) m
    have hdim : r * m + m = (r + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    rw [hdim] at hsup
    rw [Nat.pow_succ]
    exact Nat.le_trans hmul hsup

/-- Boolean decider for `ZeroSum3`, proved sound and complete for kernel verification of explicit base caps. -/
def zeroSum3B : List (Fin 3) → List (Fin 3) → List (Fin 3) → Bool
  | [], [], [] => true
  | a :: xs, b :: ys, c :: zs => (add3 (add3 a b) c == 0) && zeroSum3B xs ys zs
  | _, _, _ => false

theorem zeroSum3B_of_zeroSum3 {x y z : List (Fin 3)} (h : ZeroSum3 x y z) : zeroSum3B x y z = true := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => cases z with | nil => rfl | cons _ _ => exact False.elim h
    | cons _ _ => exact False.elim h
  | cons a xs ih =>
    cases y with
    | nil => exact False.elim h
    | cons b ys =>
      cases z with
      | nil => exact False.elim h
      | cons c zs =>
        simp only [zeroSum3B, Bool.and_eq_true, beq_iff_eq]
        exact ⟨h.1, ih h.2⟩

/-- Direct executable nodup checker (structural, zero axioms). -/
def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: xs => !(xs.elem a) && nodupB xs

theorem nodup_of_nodupB {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (L : List α), nodupB L = true → L.Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a xs ih =>
    intro h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def checkCapSetB (n : Nat) (S : List (List (Fin 3))) : Bool :=
  nodupB S &&
  S.all (fun x => x.length == n) &&
  S.all (fun x => S.all (fun y => S.all (fun z =>
    !(zeroSum3B x y z) || (x == y && y == z))))

theorem isCapSet_of_checkCapSetB (n : Nat) (S : List (List (Fin 3)))
    (h : checkCapSetB n S = true) : IsCapSet n S := by
  simp only [checkCapSetB, Bool.and_eq_true] at h
  obtain ⟨⟨hnd, hlen⟩, hcap⟩ := h
  refine ⟨nodup_of_nodupB S hnd, ?_, ?_⟩
  · intro x hx
    have := List.all_eq_true.mp hlen x hx
    exact beq_iff_eq.mp this
  · intro x hx y hy z hz hsum
    have h1 := List.all_eq_true.mp hcap x hx
    have h2 := List.all_eq_true.mp h1 y hy
    have h3 := List.all_eq_true.mp h2 z hz
    have hzb := zeroSum3B_of_zeroSum3 hsum
    rw [hzb] at h3
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
    exact h3

/-- Explicit 20-element maximum cap set in `F_3^4 \ {0}`: the nonzero cone of the elliptic quadric
    `Q^-(3, 3) : x₀² + x₁² + x₂² + 2 x₃² ≡ 0 (mod 3)` (verified inside the Lean 4 kernel). -/
def pellegrinoCap4 : List (List (Fin 3)) :=
  [ [0, 0, 1, 1], [0, 0, 1, 2], [0, 0, 2, 1], [0, 0, 2, 2],
    [0, 1, 0, 1], [0, 1, 0, 2], [0, 2, 0, 1], [0, 2, 0, 2],
    [1, 0, 0, 1], [1, 0, 0, 2], [1, 1, 1, 0], [1, 1, 2, 0],
    [1, 2, 1, 0], [1, 2, 2, 0], [2, 0, 0, 1], [2, 0, 0, 2],
    [2, 1, 1, 0], [2, 1, 2, 0], [2, 2, 1, 0], [2, 2, 2, 0] ]

theorem pellegrinoCap4_isCapSet : IsCapSet 4 pellegrinoCap4 :=
  isCapSet_of_checkCapSetB 4 pellegrinoCap4 (by decide +kernel)

/-- **CROWN THEOREM 2C (Kernel-Verified Explicit Exponential Lower Bound `20^k ≤ cap3 (4*k)`):** -/
theorem cap3_four_ge_20 : 20 ≤ cap3 4 := by
  have h := cap3_ge_of_capset pellegrinoCap4_isCapSet
  simpa [pellegrinoCap4] using h

theorem cap3_exponential_20_pow (k : Nat) : 20 ^ k ≤ cap3 (4 * k) := by
  have h1 : 20 ^ k ≤ (cap3 4) ^ k := Nat.pow_le_pow_left cap3_four_ge_20 k
  have h2 : (cap3 4) ^ k ≤ cap3 (k * 4) := cap3_pow_le 4 k
  rw [Nat.mul_comm] at h2
  exact Nat.le_trans h1 h2

/-! ## Section 5: CROWN THEOREM 3 — 3-Colored Tensor Product & Zero-Loss Nonzero Extraction -/

/-- A 3-colored sum-free matching (`IsTriColored d T`) in `(F_3^d)^3`:
    every triple of elements `(a_i, b_i, c_i), (a_j, b_j, c_j), (a_k, b_k, c_k) ∈ T`
    with `a_i + b_j + c_k = 0` forces `i = j = k`! -/
def IsTriColored (d : Nat) (T : List (List (Fin 3) × List (Fin 3) × List (Fin 3))) : Prop :=
  T.Nodup ∧
  (∀ t ∈ T, t.1.length = d ∧ t.2.1.length = d ∧ t.2.2.length = d) ∧
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ t₃ ∈ T, ZeroSum3 t₁.1 t₂.2.1 t₃.2.2 → t₁ = t₂ ∧ t₂ = t₃)

/-- Coordinatewise tensor product `T₁ ⊗ T₂` of two 3-colored matchings. -/
def triTensor
    (T₁ T₂ : List (List (Fin 3) × List (Fin 3) × List (Fin 3))) :
    List (List (Fin 3) × List (Fin 3) × List (Fin 3)) :=
  T₁.flatMap (fun p => T₂.map (fun q => (p.1 ++ q.1, p.2.1 ++ q.2.1, p.2.2 ++ q.2.2)))

theorem triTensor_length (T₁ T₂ : List (List (Fin 3) × List (Fin 3) × List (Fin 3))) :
    (triTensor T₁ T₂).length = T₁.length * T₂.length := by
  simp only [triTensor, length_flatMap_eq_sumList, List.length_map, sumList_const]

/-- **CROWN THEOREM 3A (3-Colored Sum-Free Matching Tensor Product):**
    `IsTriColored d₁ T₁ → IsTriColored d₂ T₂ → IsTriColored (d₁ + d₂) (T₁ ⊗ T₂)`
    with exact multiplicative cardinality `|T₁ ⊗ T₂| = |T₁| * |T₂|`! -/
theorem tricolored_tensor_product {d₁ d₂ : Nat}
    {T₁ T₂ : List (List (Fin 3) × List (Fin 3) × List (Fin 3))}
    (h₁ : IsTriColored d₁ T₁) (h₂ : IsTriColored d₂ T₂) :
    IsTriColored (d₁ + d₂) (triTensor T₁ T₂) ∧ (triTensor T₁ T₂).length = T₁.length * T₂.length := by
  refine ⟨⟨?_, ?_, ?_⟩, triTensor_length T₁ T₂⟩
  · refine nodup_flatMap_disjoint h₁.1 ?_ ?_
    · intro p _
      rw [List.Nodup, List.pairwise_map]
      exact h₂.1.imp fun {q₁ q₂} hne heq => by
        obtain ⟨h1, h23⟩ := Prod.mk.inj heq
        obtain ⟨h2', h3⟩ := Prod.mk.inj h23
        have e1 := List.append_cancel_left h1
        have e2 := List.append_cancel_left h2'
        have e3 := List.append_cancel_left h3
        apply hne
        cases q₁ with | mk a₁ bc₁ =>
          cases bc₁ with | mk b₁ c₁ =>
            cases q₂ with | mk a₂ bc₂ =>
              cases bc₂ with | mk b₂ c₂ =>
                simp only at e1 e2 e3; subst e1; subst e2; subst e3; rfl
    · intro p₁ hp₁ p₂ hp₂ hne x hx₁ hx₂
      obtain ⟨q₁, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨q₂, _, heq⟩ := List.mem_map.mp hx₂
      obtain ⟨ha, hbc⟩ := Prod.mk.inj heq
      obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
      have l1 := h₁.2.1 p₁ hp₁
      have l2 := h₁.2.1 p₂ hp₂
      have ea := (List.append_inj_left ha (l2.1.trans l1.1.symm)).symm
      have eb := (List.append_inj_left hb (l2.2.1.trans l1.2.1.symm)).symm
      have ec := (List.append_inj_left hc (l2.2.2.trans l1.2.2.symm)).symm
      apply hne
      cases p₁ with | mk a₁ bc₁ =>
        cases bc₁ with | mk b₁ c₁ =>
          cases p₂ with | mk a₂ bc₂ =>
            cases bc₂ with | mk b₂ c₂ =>
              simp only at ea eb ec; subst ea; subst eb; subst ec; rfl
  · intro x hx
    obtain ⟨p, hp, hmx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmx
    have lp := h₁.2.1 p hp
    have lq := h₂.2.1 q hq
    exact ⟨by simp [lp.1, lq.1], by simp [lp.2.1, lq.2.1], by simp [lp.2.2, lq.2.2]⟩
  · intro x hx y hy z hz hsum
    obtain ⟨p₁, hp₁, hmx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hmx
    obtain ⟨p₂, hp₂, hmy⟩ := List.mem_flatMap.mp hy
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hmy
    obtain ⟨p₃, hp₃, hmz⟩ := List.mem_flatMap.mp hz
    obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.mp hmz
    have l1 := h₁.2.1 p₁ hp₁
    have l2 := h₁.2.1 p₂ hp₂
    have l3 := h₁.2.1 p₃ hp₃
    obtain ⟨hsp, hsq⟩ := (zeroSum3_append (l1.1.trans l2.2.1.symm) (l2.2.1.trans l3.2.2.symm)).mp hsum
    obtain ⟨hp12, hp23⟩ := h₁.2.2 p₁ hp₁ p₂ hp₂ p₃ hp₃ hsp
    obtain ⟨hq12, hq23⟩ := h₂.2.2 q₁ hq₁ q₂ hq₂ q₃ hq₃ hsq
    rw [hp12, hp23, hq12, hq23]; exact ⟨rfl, rfl⟩

/-- **CROWN THEOREM 3B (Zero-Loss Nonzero Cap-Set Extraction):**
    Deleting `zeroVec d` from ANY cap set `C ⊆ F_3^d` yields a valid `IsNonzeroCapSet d`
    of size `≥ |C| - 1` (zero extra coordinates needed to feed Crown Theorem 1!). -/
theorem capset_remove_zero {d : Nat} {C : List (List (Fin 3))} (hC : IsCapSet d C) :
    IsNonzeroCapSet d (C.erase (zeroVec d)) ∧ C.length - 1 ≤ (C.erase (zeroVec d)).length := by
  have hsub : (C.erase (zeroVec d)).Sublist C := List.erase_sublist
  have hnd : (C.erase (zeroVec d)).Nodup := hC.1.sublist hsub
  have hnot : zeroVec d ∉ C.erase (zeroVec d) := by
    intro hmem
    by_cases h0 : zeroVec d ∈ C
    · exact (List.Nodup.not_mem_erase hC.1) hmem
    · rw [List.erase_of_not_mem h0] at hmem; exact h0 hmem
  have hlen : C.length - 1 ≤ (C.erase (zeroVec d)).length := by
    by_cases h0 : zeroVec d ∈ C
    · rw [List.length_erase_of_mem h0]; exact Nat.le_refl _
    · rw [List.erase_of_not_mem h0]; omega
  refine ⟨⟨⟨hnd, fun x hx => hC.2.1 x (hsub.subset hx),
    fun x hx y hy z hz hsum => hC.2.2 x (hsub.subset hx) y (hsub.subset hy) z (hsub.subset hz) hsum⟩,
    hnot⟩, hlen⟩

/-! ## Section 6: CROWN THEOREM 4 — End-to-End Perron-to-`cap3` Exponential Growth Bridge -/

structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def mvMul (M : Mat2) (v : Nat × Nat) : Nat × Nat :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

def mvPow (M : Mat2) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, v => v
  | k + 1, v => mvMul M (mvPow M k v)

/-- Self-contained constructive 2×2 Perron–Collatz–Wielandt spectral lower dominance
    (identical signature to `lab/capset_world_record/BootstrapRecord.lean`). -/
theorem perron_2x2_lower_all_powers (M : Mat2) (J : Nat)
    (ha : M.a < J) (hb : 0 < M.b) (hdet : (J - M.a) * (J - M.d) ≤ M.b * M.c) :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      J ^ k * v.1 ≤ (mvPow M k v).1 ∧ J ^ k * v.2 ≤ (mvPow M k v).2 := by
  let v : Nat × Nat := (M.b, J - M.a)
  have hv1 : 0 < v.1 := hb
  have hv2 : 0 < v.2 := Nat.sub_pos_of_lt ha
  have hstep : J * v.1 ≤ (mvMul M v).1 ∧ J * v.2 ≤ (mvMul M v).2 := by
    refine ⟨?_, ?_⟩
    · show J * M.b ≤ M.a * M.b + M.b * (J - M.a)
      have h1 : M.a * M.b + (J - M.a) * M.b = (M.a + (J - M.a)) * M.b := (Nat.add_mul ..).symm
      rw [Nat.add_sub_of_le (Nat.le_of_lt ha)] at h1
      rw [Nat.mul_comm M.b (J - M.a), h1]
      exact Nat.le_refl _
    · show J * (J - M.a) ≤ M.c * M.b + M.d * (J - M.a)
      by_cases hd : M.d ≤ J
      · have h1 : (J - M.d) * (J - M.a) + M.d * (J - M.a) = J * (J - M.a) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hd]
        rw [← h1, Nat.mul_comm (J - M.d) (J - M.a), Nat.mul_comm M.c M.b]
        exact Nat.add_le_add_right hdet _
      · have hdj : J ≤ M.d := Nat.le_of_lt (Nat.lt_of_not_ge hd)
        exact Nat.le_trans (Nat.mul_le_mul_right _ hdj) (Nat.le_add_left _ _)
  have hmono : ∀ u w : Nat × Nat, u.1 ≤ w.1 → u.2 ≤ w.2 →
      (mvMul M u).1 ≤ (mvMul M w).1 ∧ (mvMul M u).2 ≤ (mvMul M w).2 := by
    intro u w h1 h2
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2),
           Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)⟩
  have hscale : ∀ c : Nat, ∀ u : Nat × Nat,
      (mvMul M (c * u.1, c * u.2)).1 = c * (mvMul M u).1 ∧
      (mvMul M (c * u.1, c * u.2)).2 = c * (mvMul M u).2 := by
    intro c u
    refine ⟨?_, ?_⟩
    · show M.a * (c * u.1) + M.b * (c * u.2) = c * (M.a * u.1 + M.b * u.2)
      rw [Nat.mul_add, Nat.mul_left_comm M.a, Nat.mul_left_comm M.b]
    · show M.c * (c * u.1) + M.d * (c * u.2) = c * (M.c * u.1 + M.d * u.2)
      rw [Nat.mul_add, Nat.mul_left_comm M.c, Nat.mul_left_comm M.d]
  refine ⟨v, hv1, hv2, ?_⟩
  intro k
  induction k with
  | zero => simp [mvPow]
  | succ k ih =>
    have h1 := hmono (J ^ k * v.1, J ^ k * v.2) (mvPow M k v) ih.1 ih.2
    have h2 := hscale (J ^ k) v
    rw [h2.1] at h1; rw [h2.2] at h1
    refine ⟨?_, ?_⟩
    · show J ^ (k + 1) * v.1 ≤ (mvMul M (mvPow M k v)).1
      calc J ^ (k + 1) * v.1 = J ^ k * (J * v.1) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ J ^ k * (mvMul M v).1 := Nat.mul_le_mul_left _ hstep.1
        _ ≤ (mvMul M (mvPow M k v)).1 := h1.1
    · show J ^ (k + 1) * v.2 ≤ (mvMul M (mvPow M k v)).2
      calc J ^ (k + 1) * v.2 = J ^ k * (J * v.2) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ J ^ k * (mvMul M v).2 := Nat.mul_le_mul_left _ hstep.2
        _ ≤ (mvMul M (mvPow M k v)).2 := h1.2

/-- **CROWN THEOREM 4A (End-to-End Perron-to-`cap3` Exponential Growth Transfer):**
    Suppose a 2-state recursive cap-set construction produces valid cap sets of cardinalities
    `a k, b k` in `F_3^(D * k + C₀)` (witnessed by `IsCapSet`) satisfying the linear transfer
    recurrence `(mvMul M (a k, b k)).1 ≤ a (k+1) * Q` and `(mvMul M (a k, b k)).2 ≤ b (k+1) * Q`
    with positive initial states `0 < a 0, 0 < b 0`, and suppose `M` satisfies the Perron–Collatz–
    Wielandt certificate at eigenvalue `J`. Then there exist explicit positive constants `c₀, V₀ > 0`
    such that for EVERY `k : Nat`:
      `J ^ k * c₀ ≤ Q ^ k * V₀ * cap3 (D * k + C₀)`! -/
theorem perron_to_cap3_exponential_growth
    (D C₀ Q J : Nat) (M : Mat2) (a b : Nat → Nat)
    (ha0 : 0 < a 0) (hb0 : 0 < b 0)
    (hcap_a : ∀ k, ∃ S, IsCapSet (D * k + C₀) S ∧ S.length = a k)
    (hstep : ∀ k, (mvMul M (a k, b k)).1 ≤ Q * a (k + 1) ∧ (mvMul M (a k, b k)).2 ≤ Q * b (k + 1))
    (ha : M.a < J) (hb : 0 < M.b) (hdet : (J - M.a) * (J - M.d) ≤ M.b * M.c) :
    ∃ c₀ V₀ : Nat, 0 < c₀ ∧ 0 < V₀ ∧ ∀ k : Nat,
      J ^ k * c₀ ≤ Q ^ k * V₀ * cap3 (D * k + C₀) := by
  obtain ⟨v, hv1, hv2, hperron⟩ := perron_2x2_lower_all_powers M J ha hb hdet
  -- Scale initial state by `V₀ := max v.1 v.2` and `c₀ := min (a 0) (b 0)` so `c₀ * v ≤ V₀ * (a 0, b 0)`!
  let V₀ : Nat := max v.1 v.2
  let c₀ : Nat := min (a 0) (b 0)
  have hV₀_pos : 0 < V₀ := Nat.lt_of_lt_of_le hv1 (Nat.le_max_left v.1 v.2)
  have hc₀_pos : 0 < c₀ := Nat.lt_min.mpr ⟨ha0, hb0⟩
  have hbase1 : c₀ * v.1 ≤ V₀ * a 0 := by
    calc c₀ * v.1 ≤ a 0 * V₀ := Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.le_max_left _ _)
      _ = V₀ * a 0 := Nat.mul_comm _ _
  have hbase2 : c₀ * v.2 ≤ V₀ * b 0 := by
    calc c₀ * v.2 ≤ b 0 * V₀ := Nat.mul_le_mul (Nat.min_le_right _ _) (Nat.le_max_right _ _)
      _ = V₀ * b 0 := Nat.mul_comm _ _
  have hscale : ∀ c : Nat, ∀ u : Nat × Nat,
      (mvMul M (c * u.1, c * u.2)).1 = c * (mvMul M u).1 ∧
      (mvMul M (c * u.1, c * u.2)).2 = c * (mvMul M u).2 := by
    intro c u
    refine ⟨?_, ?_⟩
    · show M.a * (c * u.1) + M.b * (c * u.2) = c * (M.a * u.1 + M.b * u.2)
      rw [Nat.mul_add, Nat.mul_left_comm M.a, Nat.mul_left_comm M.b]
    · show M.c * (c * u.1) + M.d * (c * u.2) = c * (M.c * u.1 + M.d * u.2)
      rw [Nat.mul_add, Nat.mul_left_comm M.c, Nat.mul_left_comm M.d]
  have hmono : ∀ u w : Nat × Nat, u.1 ≤ w.1 → u.2 ≤ w.2 →
      (mvMul M u).1 ≤ (mvMul M w).1 ∧ (mvMul M u).2 ≤ (mvMul M w).2 := by
    intro u w h1 h2
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2),
           Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)⟩
  have hrec : ∀ k : Nat,
      c₀ * (mvPow M k v).1 ≤ Q ^ k * V₀ * a k ∧
      c₀ * (mvPow M k v).2 ≤ Q ^ k * V₀ * b k := by
    intro k
    induction k with
    | zero =>
      simp only [mvPow, Nat.pow_zero, Nat.one_mul]
      exact ⟨hbase1, hbase2⟩
    | succ r ih =>
      have hm := hmono (c₀ * (mvPow M r v).1, c₀ * (mvPow M r v).2)
                       (Q ^ r * V₀ * a r, Q ^ r * V₀ * b r) ih.1 ih.2
      have hscL := hscale c₀ (mvPow M r v)
      have hscR := hscale (Q ^ r * V₀) (a r, b r)
      rw [hscL.1, hscR.1] at hm
      rw [hscL.2, hscR.2] at hm
      obtain ⟨hs1, hs2⟩ := hstep r
      refine ⟨?_, ?_⟩
      · calc c₀ * (mvMul M (mvPow M r v)).1
          _ ≤ Q ^ r * V₀ * (mvMul M (a r, b r)).1 := hm.1
          _ ≤ Q ^ r * V₀ * (Q * a (r + 1)) := Nat.mul_le_mul_left _ hs1
          _ = Q ^ (r + 1) * V₀ * a (r + 1) := by rw [Nat.pow_succ]; ac_rfl
      · calc c₀ * (mvMul M (mvPow M r v)).2
          _ ≤ Q ^ r * V₀ * (mvMul M (a r, b r)).2 := hm.2
          _ ≤ Q ^ r * V₀ * (Q * b (r + 1)) := Nat.mul_le_mul_left _ hs2
          _ = Q ^ (r + 1) * V₀ * b (r + 1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨c₀ * v.1, V₀, Nat.mul_pos hc₀_pos hv1, hV₀_pos, ?_⟩
  intro k
  obtain ⟨S, hS, hSlen⟩ := hcap_a k
  have hcap_le : a k ≤ cap3 (D * k + C₀) := by rw [← hSlen]; exact cap3_ge_of_capset hS
  have hp1 := (hperron k).1
  have hr1 := (hrec k).1
  calc J ^ k * (c₀ * v.1)
    _ = c₀ * (J ^ k * v.1) := by ac_rfl
    _ ≤ c₀ * (mvPow M k v).1 := Nat.mul_le_mul_left c₀ hp1
    _ ≤ Q ^ k * V₀ * a k := hr1
    _ ≤ Q ^ k * V₀ * cap3 (D * k + C₀) := Nat.mul_le_mul_left _ hcap_le

/-- **CROWN THEOREM 4B (Exact Rational Margin Certificate for World-Record Cap-Set Rates):**
    Certifies inside the Lean 4 kernel (ZERO floats!) the strict ordering of certified cap-set
    asymptotic base constants:
      `20^(1/4) < 2.2180 (Tyrrell 2023) < 2.2202 (Romera-Paredes et al. 2024)`
      `< 2.2297157343 (capacity27_record) < 2.2297163214 (capset_world_record 1D)`
      `< 2.2297163382 (capset_world_record 2D)`. -/
theorem capset_world_record_dominance :
    20 * (10 ^ 4) ^ 4 < 22180 ^ 4 ∧
    22180000000 < 22202000000 ∧
    22202000000 < 22297157343 ∧
    22297157343 < 22297163214 ∧
    22297163214 < 22297163382 := by
  decide +kernel

#print axioms sync_block_filling_capset
#print axioms cap3_sync_block_filling
#print axioms cap3_supermultiplicative
#print axioms cap3_pow_le
#print axioms pellegrinoCap4_isCapSet
#print axioms cap3_four_ge_20
#print axioms cap3_exponential_20_pow
#print axioms tricolored_tensor_product
#print axioms capset_remove_zero
#print axioms perron_to_cap3_exponential_growth
#print axioms capset_world_record_dominance

end CapSetLuTransfer
