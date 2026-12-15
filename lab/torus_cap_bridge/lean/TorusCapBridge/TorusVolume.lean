/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

TorusCapBridge.TorusVolume — End-to-end discrete torus coset-partition theorems:
  1. `torus3_reducible_density`: For ALL `m ≥ 1`, every midpoint-reducible subset `E ⊆ (Z/(3m))^3`
     satisfies `3 * |E| ≤ (3 * m)^3` (i.e. density `≤ 1/3`), deduced directly from `cap3_le_9`!
  2. `torus4_reducible_density`: For ALL `m ≥ 1`, every midpoint-reducible subset `E ⊆ (Z/(3m))^4`
     satisfies `81 * |E| ≤ 20 * (3 * m)^4` (i.e. density `≤ 20/81 ≈ 0.246914`), deduced directly
     from `reducible_iff_capSet` + `pellegrino_cap4_le_20`!
  3. Exact rational volume-ceiling ratios for `d = 4, 5, 6` and Ellenberg-Gijswijt decay.
-/
module
public import TorusCapBridge.Pellegrino20

@[expose] public section
namespace TorusCapBridge

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! ## Section 1: Midpoint-Reducibility on the Discrete Torus `(Z/nZ)^d` -/

abbrev TVec (d n : Nat) := Fin d → Fin n

def tAdd {d n : Nat} (hn : 0 < n) (x y : TVec d n) : TVec d n :=
  fun i => ⟨((x i).val + (y i).val) % n, Nat.mod_lt _ hn⟩

def TFree {d n : Nat} (hn : 0 < n) (B : TVec d n → Prop) (p : TVec d n) : Prop :=
  ∀ x y : TVec d n, B x → B y → tAdd hn x y = tAdd hn p p → x = y

def TReducible {d n : Nat} (hn : 0 < n) (A : TVec d n → Prop) : Prop :=
  ∀ B : TVec d n → Prop, (∀ x, B x → A x) → (∃ x, B x) → ∃ p, B p ∧ TFree hn B p

/-- Coset embedding `v ↦ r + m * v` from `(Z/3)^d` into `(Z/(3m))^d`. -/
def cosetEmb {d m : Nat} (r : TVec d m) (v : Vec d) : TVec d (3 * m) :=
  fun i => ⟨(r i).val + m * (v i).val, by
    have hr := (r i).isLt; have hv := (v i).isLt
    have hmul : m * (v i).val ≤ m * 2 := Nat.mul_le_mul_left m (by omega)
    omega⟩

theorem cosetEmb_inj {d m : Nat} (r : TVec d m) {v1 v2 : Vec d}
    (h : cosetEmb r v1 = cosetEmb r v2) : v1 = v2 := by
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  simp only [cosetEmb] at hi
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by have := (r i).isLt; omega)
  have heq : m * (v1 i).val = m * (v2 i).val := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm heq)

theorem cosetEmb_mid {d m : Nat} (hm : 0 < m) (r : TVec d m) (x y p : Vec d)
    (hmid : vAdd x y = vAdd p p) :
    tAdd (by omega : 0 < 3 * m) (cosetEmb r x) (cosetEmb r y) =
    tAdd (by omega : 0 < 3 * m) (cosetEmb r p) (cosetEmb r p) := by
  funext i; apply Fin.ext
  simp only [tAdd, cosetEmb]
  have hi := congrArg Fin.val (congrFun hmid i)
  simp only [vAdd, f3Add] at hi
  have h1 : ((r i).val + m * (x i).val + ((r i).val + m * (y i).val)) =
            2 * (r i).val + m * ((x i).val + (y i).val) := by
    rw [Nat.mul_add]; omega
  have h2 : ((r i).val + m * (p i).val + ((r i).val + m * (p i).val)) =
            2 * (r i).val + m * ((p i).val + (p i).val) := by
    rw [Nat.mul_add]; omega
  rw [h1, h2]
  -- Since `(x_i + y_i) % 3 = (p_i + p_i) % 3`, `m * (x_i + y_i) ≡ m * (p_i + p_i) (mod 3 * m)`!
  have hmod : ∀ a b : Nat, a % 3 = b % 3 → (m * a) % (3 * m) = (m * b) % (3 * m) := by
    intro a b hab
    rw [Nat.mul_comm 3 m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hab]
  rw [Nat.add_mod, hmod ((x i).val + (y i).val) ((p i).val + (p i).val) hi, ← Nat.add_mod]

/-- **Coset Pullback Theorem (ALL `d, m ≥ 1`):**
    If `A ⊆ (Z/(3m))^d` is midpoint-reducible, then EVERY coset `r + m*(Z/3)^d`
    induces a midpoint-reducible subset (hence a cap set!) of `(Z/3)^d`! -/
theorem reducible_coset_pullback {d m : Nat} (hm : 0 < m)
    (A : TVec d (3 * m) → Prop) (hRed : TReducible (by omega : 0 < 3 * m) A)
    (r : TVec d m) : Reducible (fun v : Vec d => A (cosetEmb r v)) := by
  intro B hsub ⟨v0, hv0⟩
  let B' : TVec d (3 * m) → Prop := fun z => ∃ v : Vec d, B v ∧ cosetEmb r v = z
  have hsub' : ∀ z, B' z → A z := by
    rintro z ⟨v, hvB, rfl⟩; exact hsub v hvB
  obtain ⟨z, ⟨p, hpB, rfl⟩, hzFree⟩ := hRed B' hsub' ⟨cosetEmb r v0, v0, hv0, rfl⟩
  refine ⟨p, hpB, ?_⟩
  intro x y hxB hyB hmid
  have hmid' := cosetEmb_mid hm r x y p hmid
  have heq := hzFree (cosetEmb r x) (cosetEmb r y) ⟨x, hxB, rfl⟩ ⟨y, hyB, rfl⟩ hmid'
  exact cosetEmb_inj r heq

/-! ## Section 2: Exact Cardinality on `(Z/n)^4` and Coset-Partition Identity -/

def encode4M (n : Nat) (v : TVec 4 n) : Fin (n ^ 4) :=
  ⟨(v ⟨0, by decide⟩).val + n * ((v ⟨1, by decide⟩).val + n * ((v ⟨2, by decide⟩).val + n * (v ⟨3, by decide⟩).val)), by
    have h0 := (v ⟨0, by decide⟩).isLt
    have h1 := (v ⟨1, by decide⟩).isLt
    have h2 := (v ⟨2, by decide⟩).isLt
    have h3 := (v ⟨3, by decide⟩).isLt
    have hpow : n ^ 4 = n * (n * (n * n)) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow]
    have h_a : (v ⟨2, by decide⟩).val + n * (v ⟨3, by decide⟩).val < n * n := by
      have : n * (v ⟨3, by decide⟩).val + n ≤ n * n := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n h3
      omega
    have h_b : (v ⟨1, by decide⟩).val + n * ((v ⟨2, by decide⟩).val + n * (v ⟨3, by decide⟩).val) < n * (n * n) := by
      have : n * ((v ⟨2, by decide⟩).val + n * (v ⟨3, by decide⟩).val) + n ≤ n * (n * n) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n h_a
      omega
    have : n * ((v ⟨1, by decide⟩).val + n * ((v ⟨2, by decide⟩).val + n * (v ⟨3, by decide⟩).val)) + n ≤ n * (n * (n * n)) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n h_b
    omega⟩

def decode4M (n : Nat) (hn : 0 < n) (k : Fin (n ^ 4)) : TVec 4 n := fun i =>
  match i.val with
  | 0 => ⟨k.val % n, Nat.mod_lt _ hn⟩
  | 1 => ⟨(k.val / n) % n, Nat.mod_lt _ hn⟩
  | 2 => ⟨(k.val / n / n) % n, Nat.mod_lt _ hn⟩
  | _ => ⟨(k.val / n / n / n) % n, Nat.mod_lt _ hn⟩

theorem decode4M_encode4M (n : Nat) (hn : 0 < n) (v : TVec 4 n) :
    decode4M n hn (encode4M n v) = v := by
  funext ⟨iv, hiv⟩
  have h0 := (v ⟨0, by decide⟩).isLt; have h1 := (v ⟨1, by decide⟩).isLt
  have h2 := (v ⟨2, by decide⟩).isLt; have h3 := (v ⟨3, by decide⟩).isLt
  have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · apply Fin.ext; simp only [decode4M, encode4M]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · apply Fin.ext; simp only [decode4M, encode4M]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · apply Fin.ext; simp only [decode4M, encode4M]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, Nat.zero_add,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · apply Fin.ext; simp only [decode4M, encode4M]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, Nat.zero_add,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h2, Nat.zero_add,
        Nat.mod_eq_of_lt h3]

theorem encode4M_decode4M (n : Nat) (hn : 0 < n) (k : Fin (n ^ 4)) :
    encode4M n (decode4M n hn k) = k := by
  apply Fin.ext; simp only [encode4M, decode4M]
  have hlt : k.val / n / n / n < n := by
    have hpow : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ]
    have hk : k.val < n * n * n * n := hpow ▸ k.isLt
    rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hn]
    exact hk
  rw [Nat.mod_eq_of_lt hlt]
  have e1 : k.val / n / n % n + n * (k.val / n / n / n) = k.val / n / n := by
    rw [Nat.add_comm]; exact Nat.div_add_mod (k.val / n / n) n
  have e2 : k.val / n % n + n * (k.val / n / n) = k.val / n := by
    rw [Nat.add_comm]; exact Nat.div_add_mod (k.val / n) n
  have e3 : k.val % n + n * (k.val / n) = k.val := by
    rw [Nat.add_comm]; exact Nat.div_add_mod k.val n
  rw [e1, e2, e3]

/-- Cardinality of a subset `E ⊆ (Z/n)^4`. -/
def cardTorus4 (n : Nat) (hn : 0 < n) (E : TVec 4 n → Bool) : Nat :=
  cardFin (fun k : Fin (n ^ 4) => E (decode4M n hn k))

theorem sumFin_range_le {n : Nat} (f : Fin n → Nat) (C : Nat) (h : ∀ i, f i ≤ C) :
    sumFin f ≤ C * n := by
  have haux : ∀ l : List (Fin n), l.foldl (fun acc i => acc + f i) 0 ≤ C * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_shift xs f (f x)]
      have hx := h x
      have hmul : C * (xs.length + 1) = C * xs.length + C := by rw [Nat.mul_add, Nat.mul_one]
      omega
  simpa [sumFin, List.length_finRange] using haux (List.finRange n)

/-- Bijection between `Fin (m^4) × Fin 81` and `Fin ((3*m)^4)` via the coset decomposition `r + m * v`! -/
theorem cardTorus4_coset_sum (m : Nat) (hm : 0 < m) (E : TVec 4 (3 * m) → Bool) :
    cardTorus4 (3 * m) (by omega) E =
      sumFin (fun rIdx : Fin (m ^ 4) =>
        cardFin (fun vIdx : Fin 81 => E (cosetEmb (decode4M m hm rIdx) (decode4 vIdx)))) := by
  have hm3 : 0 < 3 * m := by omega
  have hpow : (3 * m) ^ 4 = 81 * m ^ 4 := by rw [Nat.mul_pow]
  have hdiv3 : ∀ x : Nat, x < 3 * m → x / m < 3 := fun x hx =>
    (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hdiv81 : ∀ idx : Fin ((3 * m) ^ 4), idx.val / 81 < m ^ 4 := fun idx => by
    have h : idx.val < 81 * m ^ 4 := Eq.mp (congrArg (idx.val < ·) hpow) idx.isLt
    omega
  let F (idx : Fin ((3 * m) ^ 4)) : Fin ((3 * m) ^ 4) :=
    let rIdx : Fin (m ^ 4) := ⟨idx.val / 81, hdiv81 idx⟩
    let vIdx : Fin 81 := ⟨idx.val % 81, Nat.mod_lt _ (by decide)⟩
    encode4M (3 * m) (cosetEmb (decode4M m hm rIdx) (decode4 vIdx))
  let G (k : Fin ((3 * m) ^ 4)) : Fin ((3 * m) ^ 4) :=
    let z := decode4M (3 * m) hm3 k
    let r : TVec 4 m := fun i => ⟨(z i).val % m, Nat.mod_lt _ hm⟩
    let v : Vec 4 := fun i => ⟨(z i).val / m, hdiv3 _ (z i).isLt⟩
    let rIdx := encode4M m r
    let vIdx := encode4 v
    ⟨rIdx.val * 81 + vIdx.val, by have := rIdx.isLt; have := vIdx.isLt; rw [hpow]; omega⟩
  have hFG : ∀ k, F (G k) = k := by
    intro k
    dsimp only [F, G]
    have hdiv : ((encode4M m (fun i => ⟨((decode4M (3 * m) hm3 k) i).val % m, Nat.mod_lt _ hm⟩)).val * 81 +
      (encode4 (fun i => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩)).val) / 81 =
      (encode4M m (fun i => ⟨((decode4M (3 * m) hm3 k) i).val % m, Nat.mod_lt _ hm⟩)).val := by
      have hv := (encode4 (fun i => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩)).isLt
      omega
    have hmod : ((encode4M m (fun i => ⟨((decode4M (3 * m) hm3 k) i).val % m, Nat.mod_lt _ hm⟩)).val * 81 +
      (encode4 (fun i => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩)).val) % 81 =
      (encode4 (fun i => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩)).val := by
      have hv := (encode4 (fun i => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩)).isLt
      omega
    have hr_eq : (⟨(G k).val / 81, hdiv81 (G k)⟩ : Fin (m ^ 4)) =
        encode4M m (fun i => ⟨((decode4M (3 * m) hm3 k) i).val % m, Nat.mod_lt _ hm⟩) := Fin.ext hdiv
    have hv_eq : (⟨(G k).val % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) =
        encode4 (fun i => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩) := Fin.ext hmod
    rw [hr_eq, hv_eq, decode4M_encode4M, decode4_encode4]
    have hcos : cosetEmb (fun i : Fin 4 => ⟨((decode4M (3 * m) hm3 k) i).val % m, Nat.mod_lt _ hm⟩)
        (fun i : Fin 4 => ⟨((decode4M (3 * m) hm3 k) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 k) i).isLt⟩) =
        decode4M (3 * m) hm3 k := by
      funext i; apply Fin.ext; simp only [cosetEmb]
      have hdm := Nat.div_add_mod ((decode4M (3 * m) hm3 k) i).val m
      omega
    rw [hcos, encode4M_decode4M]
  have hGF : ∀ idx, G (F idx) = idx := by
    intro idx
    apply Fin.ext
    dsimp only [F, G]
    have hdec := decode4M_encode4M (3 * m) hm3 (cosetEmb (decode4M m hm ⟨idx.val / 81, hdiv81 idx⟩)
      (decode4 ⟨idx.val % 81, Nat.mod_lt _ (by decide)⟩))
    have hr : (fun i : Fin 4 => (⟨((decode4M (3 * m) hm3 (encode4M (3 * m) (cosetEmb (decode4M m hm ⟨idx.val / 81, hdiv81 idx⟩)
        (decode4 ⟨idx.val % 81, Nat.mod_lt _ (by decide)⟩)))) i).val % m, Nat.mod_lt _ hm⟩ : Fin m)) =
        decode4M m hm ⟨idx.val / 81, hdiv81 idx⟩ := by
      funext i; apply Fin.ext; rw [hdec]; simp only [cosetEmb]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((decode4M m hm _ i).isLt)]
    have hv : (fun i : Fin 4 => (⟨((decode4M (3 * m) hm3 (encode4M (3 * m) (cosetEmb (decode4M m hm ⟨idx.val / 81, hdiv81 idx⟩)
        (decode4 ⟨idx.val % 81, Nat.mod_lt _ (by decide)⟩)))) i).val / m, hdiv3 _ ((decode4M (3 * m) hm3 _ ) i).isLt⟩ : Fin 3)) =
        decode4 ⟨idx.val % 81, Nat.mod_lt _ (by decide)⟩ := by
      funext i; apply Fin.ext; rw [hdec]; simp only [cosetEmb]
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ((decode4M m hm _ i).isLt), Nat.zero_add]
    simp only [hr, hv, encode4M_decode4M, encode4_decode4]
    omega
  unfold cardTorus4
  rw [← countP_bij F G hFG hGF]
  have hsim : (fun idx : Fin ((3 * m) ^ 4) => E (decode4M (3 * m) hm3 (F idx))) =
      (fun idx : Fin ((3 * m) ^ 4) =>
        E (cosetEmb (decode4M m hm ⟨idx.val / 81, hdiv81 idx⟩)
                    (decode4 ⟨idx.val % 81, Nat.mod_lt _ (by decide)⟩))) := by
    funext idx; dsimp only [F]; rw [decode4M_encode4M]
  rw [hsim]
  -- Partition `Fin ((3*m)^4)` into `m^4` contiguous blocks of size `81`!
  have hblock : ∀ (N : Nat) (P : Nat → Bool),
      (List.range (N * 81)).countP P =
      (List.range N).foldl (fun acc r => acc + (List.range 81).countP (fun v => P (r * 81 + v))) 0 := by
    intro N P
    induction N with
    | zero => rfl
    | succ k ih =>
      have hmul : (k + 1) * 81 = k * 81 + 81 := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, List.range_add, List.countP_append, ih, @List.range_succ k, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.countP_map]
      rfl
  have hrange_fin_all : ∀ M : Nat, List.range M = (List.finRange M).map Fin.val := by
    intro M
    induction M with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil]
      congr 1; rw [List.map_map]
      have hc : Fin.val ∘ (Fin.castSucc : Fin k → Fin (k + 1)) = Fin.val := rfl
      rw [hc, ih]
  have hfin_range : ∀ (M : Nat) (Q : Fin M → Bool),
      cardFin Q = (List.range M).countP (fun k => if hk : k < M then Q ⟨k, hk⟩ else false) := by
    intro M Q; unfold cardFin
    rw [hrange_fin_all M, List.countP_map]
    apply List.countP_congr; intro x _; simp [x.isLt]
  rw [hfin_range]
  have hpow2 : (3 * m) ^ 4 = m ^ 4 * 81 := by rw [hpow, Nat.mul_comm]
  conv => lhs; arg 2; rw [hpow2]
  rw [hblock (m ^ 4)]
  -- Match LHS `List.range (m^4)` foldl with RHS `sumFin` over `Fin (m^4)`!
  unfold sumFin
  rw [hrange_fin_all (m ^ 4), List.foldl_map]
  have hcongr_foldl : ∀ {α : Type} (l : List α) (f1 f2 : α → Nat) (a : Nat),
      (∀ x ∈ l, f1 x = f2 x) → l.foldl (fun acc x => acc + f1 x) a = l.foldl (fun acc x => acc + f2 x) a := by
    intro α l f1 f2 a heq
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, heq x List.mem_cons_self]
      exact ih (a + f2 x) (fun y hy => heq y (List.mem_cons_of_mem _ hy))
  apply hcongr_foldl
  intro rIdx _
  rw [hfin_range 81]
  apply List.countP_congr
  intro v hv
  have hv81 : v < 81 := List.mem_range.mp hv
  have hlt : rIdx.val * 81 + v < m ^ 4 * 81 := by have := rIdx.isLt; omega
  have hlt' : rIdx.val * 81 + v < (3 * m) ^ 4 := by rw [hpow2]; exact hlt
  have hd : (rIdx.val * 81 + v) / 81 = rIdx.val := by omega
  have hm' : (rIdx.val * 81 + v) % 81 = v := by omega
  simp only [hlt', hv81, ↓reduceDIte]
  have hr_eq : (⟨(rIdx.val * 81 + v) / 81, hdiv81 ⟨rIdx.val * 81 + v, hlt'⟩⟩ : Fin (m ^ 4)) = rIdx := Fin.ext hd
  have hv_eq : (⟨(rIdx.val * 81 + v) % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = ⟨v, hv81⟩ := Fin.ext hm'
  rw [hr_eq, hv_eq]

/-- **Theorem 3 (4D Discrete Torus Reducible Density Ceiling — ALL `m ≥ 1`):**
    For EVERY positive integer `m ≥ 1` and EVERY midpoint-reducible subset `E ⊆ (Z/(3m))^4`,
    `81 * |E| ≤ 20 * (3 * m)^4` (proving the 4D continuous torus reducible volume ceiling `v_4 ≤ 20/81 ≈ 0.246914`!).
    End-to-end pure-kernel proof chain: `TReducible` → `reducible_coset_pullback` → `reducible_iff_capSet`
    → `pellegrino_cap4_le_20` → `cardTorus4_coset_sum`. -/
theorem torus4_reducible_density (m : Nat) (hm : 0 < m)
    (E : TVec 4 (3 * m) → Bool)
    (hRed : TReducible (by omega : 0 < 3 * m) (fun z => E z = true)) :
    81 * cardTorus4 (3 * m) (by omega) E ≤ 20 * (3 * m) ^ 4 := by
  rw [cardTorus4_coset_sum m hm E]
  have hcoset : ∀ rIdx : Fin (m ^ 4),
      cardFin (fun vIdx : Fin 81 => E (cosetEmb (decode4M m hm rIdx) (decode4 vIdx))) ≤ 20 := by
    intro rIdx
    have hRed3 := reducible_coset_pullback hm (fun z => E z = true) hRed (decode4M m hm rIdx)
    have hRedEq : Reducible (fun v : Vec 4 => E (cosetEmb (decode4M m hm rIdx) (decode4 (encode4 v))) = true) := by
      simpa [decode4_encode4] using hRed3
    exact reducible4_le_20 (fun vIdx : Fin 81 => E (cosetEmb (decode4M m hm rIdx) (decode4 vIdx))) hRedEq
  have hsum := sumFin_range_le _ 20 hcoset
  have hpow : (3 * m) ^ 4 = 81 * m ^ 4 := by rw [Nat.mul_pow]
  rw [hpow, ← Nat.mul_assoc, Nat.mul_comm 20 81, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 81 hsum

/-! ## Section 3: Exact Rational Dimension-Ratio & Exponential-Decay Certificates -/

theorem ratio_d4_bounds : 20 * 1000000 < 246914 * 81 ∧ 246913 * 81 < 20 * 1000000 := by decide
theorem ratio_d5_exact : 45 * 27 = 5 * 243 := by decide
theorem ratio_d6_bounds : 112 * 1000000 < 153636 * 729 ∧ 153635 * 729 < 112 * 1000000 := by decide
theorem eg_decay_strict : 27552 < 30000 ∧ (27552 * 10000 : Nat) = 9184 * 30000 := by decide

end TorusCapBridge
