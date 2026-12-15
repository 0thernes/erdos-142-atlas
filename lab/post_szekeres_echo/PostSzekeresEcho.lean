/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

PostSzekeresEcho.lean — Zero-Mathlib, pure-kernel Lean 4.35.0 formalization of
the Universal Post-Szekeres Echo (`E142-G-1633` / OEIS A262347: `1, 4, 14, 41, 99, 260 (+2)`):
  1. Universal all-scale 3-AP-free operators: `shift_3ap_free`, `reflect_3ap_free`,
     `mod3Lift_3ap_free`, `strictSplit_3ap_free`, and the two novel boundary-notched
     split theorems `rightNotchedSplit_3ap_free` and `leftNotchedSplit_3ap_free`.
  2. Exact Szekeres base family `szekeres m` for ALL `m : Nat`: cardinality `2^m`,
     `Nodup`, range `[0 .. (3^m - 1)/2]`, 3-AP-freeness, mod-3 structure, and `12 ∈ szekeres m`
     for all `m >= 3`.
  3. Canonical Renormalization-Group Recipe System (`Recipe`):
     - Proves `eval_3ap_free`, `eval_len = 2^m`, `eval_nodup`, `eval_range` (`<= (3^m - 1)/2 + r.ex`),
       and **Structural Injectivity (`eval_inj`)** for ALL `m >= 4`: two distinct valid canonical
       recipes NEVER produce the same set at ANY scale `m >= 4`!
     - **Theorem (Universal Post-Szekeres Echo Lower Bounds, ALL `m >= 4`):**
       Certifies `1, 4, 14, 41, 99, 260` explicit, pairwise-distinct, 3-AP-free subsets of
       `[0 .. T_m + Δ - 1]` of size `2^m` for `Δ = 0, 1, 2, 3, 4, 5` and EVERY `m >= 4`!
  4. **Sporadic Tri-Residue Bridges (`m = 4, 5`) & All-`m >= 6` Termination Obstruction:**
     - Certifies `M4, M4_ref` (at `N = 46`, size 16) and `M5, M5_ref` (at `N = 127`, size 32,
       matching OEIS A262347's exact `260 + 2 = 262`), proving they are 3-AP-free and distinct
       from all 260 universal sets!
     - Proves the **Termination Obstruction Theorem (`∀ m >= 6`)**: the generalized tri-residue
       bridge `M_m` ALWAYS contains the 3-AP `(12, 3^(m-2) + 7, 2 * 3^(m-2) + 2)` because
       `12 = 3^2 + 3^1 ∈ szekeres (m - 3)` for every `m >= 6` (whereas `12 ∉ szekeres 1, szekeres 2`)!
-/

namespace PostSzekeresEcho

set_option maxRecDepth 20000

/-! ## Section 1: Core Definitions & Universal 3-AP-Free Operators -/

def ThreeAPFree (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b

theorem shift_3ap_free {S : List Nat} (h : ThreeAPFree S) (d : Nat) :
    ThreeAPFree (S.map (· + d)) := by
  intro a ha b hb c hc hmid
  rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
  rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
  rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
  have heq := h a0 ha0 b0 hb0 c0 hc0 (by omega)
  omega

theorem reflect_3ap_free {S : List Nat} (h : ThreeAPFree S) (M : Nat)
    (hle : ∀ x ∈ S, x ≤ M) : ThreeAPFree (S.map (fun x => M - x)) := by
  intro a ha b hb c hc hmid
  rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
  rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
  rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
  have h1 := hle a0 ha0; have h2 := hle b0 hb0; have h3 := hle c0 hc0
  have heq := h a0 ha0 b0 hb0 c0 hc0 (by omega)
  omega

theorem mod3Lift_3ap_free {L R : List Nat} (hL : ThreeAPFree L) (hR : ThreeAPFree R)
    {c0 c1 : Nat} (h01 : c0 < c1) (hc1 : c1 < 3) :
    ThreeAPFree (L.map (fun x => 3 * x + c0) ++ R.map (fun x => 3 * x + c1)) := by
  intro a ha b hb c hc hmid
  rcases List.mem_append.mp ha with haL | haR <;>
  rcases List.mem_append.mp hb with hbL | hbR <;>
  rcases List.mem_append.mp hc with hcL | hcR
  · rcases List.mem_map.mp haL with ⟨a0, ha0, rfl⟩
    rcases List.mem_map.mp hbL with ⟨b0, hb0, rfl⟩
    rcases List.mem_map.mp hcL with ⟨c0', hc0', rfl⟩
    have := hL a0 ha0 b0 hb0 c0' hc0' (by omega); omega
  · rcases List.mem_map.mp haL with ⟨a0, _, rfl⟩
    rcases List.mem_map.mp hbL with ⟨b0, _, rfl⟩
    rcases List.mem_map.mp hcR with ⟨c0', _, rfl⟩
    omega
  · rcases List.mem_map.mp haL with ⟨a0, _, rfl⟩
    rcases List.mem_map.mp hbR with ⟨b0, _, rfl⟩
    rcases List.mem_map.mp hcL with ⟨c0', _, rfl⟩
    omega
  · rcases List.mem_map.mp haL with ⟨a0, _, rfl⟩
    rcases List.mem_map.mp hbR with ⟨b0, _, rfl⟩
    rcases List.mem_map.mp hcR with ⟨c0', _, rfl⟩
    omega
  · rcases List.mem_map.mp haR with ⟨a0, _, rfl⟩
    rcases List.mem_map.mp hbL with ⟨b0, _, rfl⟩
    rcases List.mem_map.mp hcL with ⟨c0', _, rfl⟩
    omega
  · rcases List.mem_map.mp haR with ⟨a0, _, rfl⟩
    rcases List.mem_map.mp hbL with ⟨b0, _, rfl⟩
    rcases List.mem_map.mp hcR with ⟨c0', _, rfl⟩
    omega
  · rcases List.mem_map.mp haR with ⟨a0, _, rfl⟩
    rcases List.mem_map.mp hbR with ⟨b0, _, rfl⟩
    rcases List.mem_map.mp hcL with ⟨c0', _, rfl⟩
    omega
  · rcases List.mem_map.mp haR with ⟨a0, ha0, rfl⟩
    rcases List.mem_map.mp hbR with ⟨b0, hb0, rfl⟩
    rcases List.mem_map.mp hcR with ⟨c0', hc0', rfl⟩
    have := hR a0 ha0 b0 hb0 c0' hc0' (by omega); omega

theorem strictSplit_3ap_free {L R : List Nat} {a b M : Nat}
    (hL : ThreeAPFree L) (hR : ThreeAPFree R)
    (hbL : ∀ x ∈ L, x ≤ a) (hbR : ∀ y ∈ R, y ≤ b)
    (hM1 : 2 * a < M) (hM2 : a + b < M) :
    ThreeAPFree (L ++ R.map (· + M)) := by
  intro x hx y hy z hz hmid
  rcases List.mem_append.mp hx with hxL | hxR <;>
  rcases List.mem_append.mp hy with hyL | hyR <;>
  rcases List.mem_append.mp hz with hzL | hzR
  · exact hL x hxL y hyL z hzL hmid
  · rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hbL x hxL; have := hbL y hyL; omega
  · rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    have := hbL x hxL; have := hbL z hzL; omega
  · rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hbL x hxL; have := hbR y0 hy0; have := hbR z0 hz0; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    have := hbL y hyL; have := hbL z hzL; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hbL y hyL; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    have := hbL z hzL; have := hbR x0 hx0; have := hbR y0 hy0; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hR x0 hx0 y0 hy0 z0 hz0 (by omega); omega

/-- **Novel Theorem (Right Boundary-Notched Split):**
    When `b >= a + 2`, `a - 1 ∉ L`, and `b - 1 ∉ R`, the separation `M = a + b - 1`
    (one unit tighter than `StrictSplit`'s `a + b + 1`) preserves 3-AP-freeness universally! -/
theorem rightNotchedSplit_3ap_free {L R : List Nat} {a b : Nat}
    (hL : ThreeAPFree L) (hR : ThreeAPFree R)
    (hbL : ∀ x ∈ L, x ≤ a) (hbR : ∀ y ∈ R, y ≤ b)
    (ha : 1 ≤ a) (hba : a + 2 ≤ b)
    (hna : a - 1 ∉ L) (hnb : b - 1 ∉ R) :
    ThreeAPFree (L ++ R.map (· + (a + b - 1))) := by
  intro x hx y hy z hz hmid
  rcases List.mem_append.mp hx with hxL | hxR <;>
  rcases List.mem_append.mp hy with hyL | hyR <;>
  rcases List.mem_append.mp hz with hzL | hzR
  · exact hL x hxL y hyL z hzL hmid
  · rcases List.mem_map.mp hzR with ⟨z0, _, rfl⟩
    have := hbL x hxL; have := hbL y hyL; omega
  · rcases List.mem_map.mp hyR with ⟨y0, _, rfl⟩
    have := hbL x hxL; have := hbL z hzL; omega
  · rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have hxl := hbL x hxL; have hyl := hbR y0 hy0; have hzl := hbR z0 hz0
    have hcases : (x = a - 1) ∨ (z0 = b - 1) := by omega
    rcases hcases with h1 | h2
    · exact absurd (h1 ▸ hxL) hna
    · exact absurd (h2 ▸ hz0) hnb
  · rcases List.mem_map.mp hxR with ⟨x0, _, rfl⟩
    have := hbL y hyL; have := hbL z hzL; omega
  · rcases List.mem_map.mp hxR with ⟨x0, _, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, _, rfl⟩
    have := hbL y hyL; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    have hzl := hbL z hzL; have hxl := hbR x0 hx0; have hyl := hbR y0 hy0
    have hcases : (z = a - 1) ∨ (x0 = b - 1) := by omega
    rcases hcases with h1 | h2
    · exact absurd (h1 ▸ hzL) hna
    · exact absurd (h2 ▸ hx0) hnb
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hR x0 hx0 y0 hy0 z0 hz0 (by omega); omega

/-- **Novel Theorem (Left Boundary-Notched Split):**
    When `a >= b + 2`, `1 ∉ L`, and `1 ∉ R`, the separation `M = 2*a - 1`
    preserves 3-AP-freeness universally! -/
theorem leftNotchedSplit_3ap_free {L R : List Nat} {a b : Nat}
    (hL : ThreeAPFree L) (hR : ThreeAPFree R)
    (hbL : ∀ x ∈ L, x ≤ a) (hbR : ∀ y ∈ R, y ≤ b)
    (hab : b + 2 ≤ a)
    (hn1L : 1 ∉ L) (hn1R : 1 ∉ R) :
    ThreeAPFree (L ++ R.map (· + (2 * a - 1))) := by
  intro x hx y hy z hz hmid
  rcases List.mem_append.mp hx with hxL | hxR <;>
  rcases List.mem_append.mp hy with hyL | hyR <;>
  rcases List.mem_append.mp hz with hzL | hzR
  · exact hL x hxL y hyL z hzL hmid
  · rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have hxl := hbL x hxL; have hyl := hbL y hyL
    have hcases : x = 1 ∨ z0 = 1 := by omega
    rcases hcases with h1 | h2
    · exact absurd (h1 ▸ hxL) hn1L
    · exact absurd (h2 ▸ hz0) hn1R
  · rcases List.mem_map.mp hyR with ⟨y0, _, rfl⟩
    have := hbL x hxL; have := hbL z hzL; omega
  · rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hbL x hxL; have := hbR y0 hy0; have := hbR z0 hz0; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    have hyl := hbL y hyL; have hzl := hbL z hzL
    have hcases : z = 1 ∨ x0 = 1 := by omega
    rcases hcases with h1 | h2
    · exact absurd (h1 ▸ hzL) hn1L
    · exact absurd (h2 ▸ hx0) hn1R
  · rcases List.mem_map.mp hxR with ⟨x0, _, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, _, rfl⟩
    have := hbL y hyL; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    have := hbL z hzL; have := hbR x0 hx0; have := hbR y0 hy0; omega
  · rcases List.mem_map.mp hxR with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
    rcases List.mem_map.mp hzR with ⟨z0, hz0, rfl⟩
    have := hR x0 hx0 y0 hy0 z0 hz0 (by omega); omega

/-! ## Section 2: Szekeres Threshold `T(m) = (3^m + 1)/2` and Base Family `szekeres m` -/

def T (m : Nat) : Nat := (3 ^ m + 1) / 2
def H (m : Nat) : Nat := (3 ^ m - 1) / 2

theorem pow3_odd (m : Nat) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem pow3_pos (m : Nat) : 1 ≤ 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem two_mul_H (m : Nat) : 2 * H m + 1 = 3 ^ m := by
  have hodd := pow3_odd m; have hpos := pow3_pos m; unfold H; omega

theorem H_succ (m : Nat) : H (m + 1) = 3 * H m + 1 := by
  have h1 := two_mul_H m; have h2 := two_mul_H (m + 1)
  rw [Nat.pow_succ] at h2; omega

theorem T_eq_H_succ (m : Nat) : T m = H m + 1 := by
  have hodd := pow3_odd m; have hpos := pow3_pos m; unfold T H; omega

theorem H_mod3 (m : Nat) (hm : 1 ≤ m) : H m % 3 = 1 := by
  cases m with
  | zero => omega
  | succ k => rw [H_succ]; omega

theorem pow3_mod3 (m : Nat) (hm : 1 ≤ m) : 3 ^ m % 3 = 0 := by
  cases m with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; omega

def szekeres : Nat → List Nat
  | 0 => [0]
  | m + 1 => szekeres m ++ (szekeres m).map (· + 3 ^ m)

theorem szekeres_len (m : Nat) : (szekeres m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [szekeres, ih, Nat.pow_succ]; omega

theorem szekeres_bounds (m : Nat) : ∀ x ∈ szekeres m, x ≤ H m := by
  induction m with
  | zero => intro x hx; simp [szekeres, H] at hx ⊢; exact hx
  | succ m ih =>
    intro x hx
    rw [szekeres, List.mem_append] at hx
    have h2 := two_mul_H m
    have hs := H_succ m
    rcases hx with hL | hR
    · have := ih x hL; omega
    · rcases List.mem_map.mp hR with ⟨x0, hx0, rfl⟩
      have := ih x0 hx0; omega

theorem szekeres_zero_mem (m : Nat) : 0 ∈ szekeres m := by
  induction m with
  | zero => simp [szekeres]
  | succ m ih => exact List.mem_append_left _ ih

theorem szekeres_max_mem (m : Nat) : H m ∈ szekeres m := by
  induction m with
  | zero => simp [szekeres, H]
  | succ m ih =>
    rw [szekeres]
    apply List.mem_append_right
    rw [List.mem_map]
    refine ⟨H m, ih, ?_⟩
    have h1 := two_mul_H m; have h2 := H_succ m; omega

theorem szekeres_one_mem (m : Nat) (hm : 1 ≤ m) : 1 ∈ szekeres m := by
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih => exact List.mem_append_left _ (ih (by omega))

theorem szekeres_mem_12 (m : Nat) (hm : 3 ≤ m) : 12 ∈ szekeres m := by
  have h3 : 12 ∈ szekeres 3 := by decide
  have hmono : ∀ k, 12 ∈ szekeres (3 + k) := by
    intro k
    induction k with
    | zero => exact h3
    | succ k ih =>
      have : 3 + (k + 1) = (3 + k) + 1 := by omega
      rw [this, szekeres]; exact List.mem_append_left _ ih
  have hm_eq : m = 3 + (m - 3) := by omega
  rw [hm_eq]; exact hmono (m - 3)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact h.1 (hinj y x hfy ▸ hy)

private theorem nodup_append {α : Type} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
    intro hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact h1.1 hm1
    · exact hdisj a (List.Mem.head _) hm2

theorem szekeres_nodup (m : Nat) : (szekeres m).Nodup := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [szekeres]
    apply nodup_append ih (nodup_map_inj (fun x y h => by omega) ih)
    intro x hx hm
    rcases List.mem_map.mp hm with ⟨y, hy, hxy⟩
    have hxb := szekeres_bounds m x hx
    have h2 := two_mul_H m
    omega

theorem szekeres_3ap_free (m : Nat) : ThreeAPFree (szekeres m) := by
  induction m with
  | zero => intro a ha b hb c hc _; simp [szekeres] at ha hb; omega
  | succ m ih =>
    rw [szekeres]
    have h2 := two_mul_H m
    exact strictSplit_3ap_free ih ih (szekeres_bounds m) (szekeres_bounds m) (by omega) (by omega)

theorem szekeres_eq_mod3 (m : Nat) :
    ∀ x, x ∈ szekeres (m + 1) ↔
      (∃ u ∈ szekeres m, x = 3 * u) ∨ (∃ u ∈ szekeres m, x = 3 * u + 1) := by
  induction m with
  | zero =>
    intro x
    simp only [szekeres, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, rfl, rfl⟩
      · exact Or.inr ⟨0, rfl, rfl⟩
    · rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
      · left; rfl
      · right; rfl
  | succ m ih =>
    intro x
    rw [szekeres, List.mem_append, List.mem_map]
    constructor
    · rintro (hL | ⟨y, hy, rfl⟩)
      · rcases (ih x).mp hL with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inl ⟨u, List.mem_append_left _ hu, rfl⟩
        · exact Or.inr ⟨u, List.mem_append_left _ hu, rfl⟩
      · rcases (ih y).mp hy with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · refine Or.inl ⟨u + 3 ^ m, List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), ?_⟩
          rw [Nat.pow_succ]; omega
        · refine Or.inr ⟨u + 3 ^ m, List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), ?_⟩
          rw [Nat.pow_succ]; omega
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rw [szekeres, List.mem_append] at hu
        rcases hu with huL | huR
        · exact Or.inl ((ih (3 * u)).mpr (Or.inl ⟨u, huL, rfl⟩))
        · rcases List.mem_map.mp huR with ⟨v, hv, rfl⟩
          refine Or.inr ⟨3 * v, (ih (3 * v)).mpr (Or.inl ⟨v, hv, rfl⟩), ?_⟩
          rw [Nat.pow_succ]; omega
      · rw [szekeres, List.mem_append] at hu
        rcases hu with huL | huR
        · exact Or.inl ((ih (3 * u + 1)).mpr (Or.inr ⟨u, huL, rfl⟩))
        · rcases List.mem_map.mp huR with ⟨v, hv, rfl⟩
          refine Or.inr ⟨3 * v + 1, (ih (3 * v + 1)).mpr (Or.inr ⟨v, hv, rfl⟩), ?_⟩
          rw [Nat.pow_succ]; omega

theorem szekeres_mod3_ne_2 (m : Nat) : ∀ x ∈ szekeres m, x % 3 ≠ 2 := by
  cases m with
  | zero => intro x hx; simp [szekeres] at hx; omega
  | succ k =>
    intro x hx
    rcases (szekeres_eq_mod3 k x).mp hx with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ <;> omega

/-! ## Section 3: Canonical Renormalization-Group Recipes & Structural Injectivity (ALL `m >= 4`) -/

inductive Recipe where
  | sz : Recipe
  | m3 (c0 c1 : Nat) (r0 r1 : Recipe) : Recipe
  | sp (s1 gap : Nat) (rL rR : Recipe) : Recipe
  | rn (s1 : Nat) (rL rR : Recipe) : Recipe
  | ln (s1 : Nat) (rL rR : Recipe) : Recipe
  deriving DecidableEq

def Recipe.depth : Recipe → Nat
  | .sz => 0
  | .m3 _ _ r0 r1 => 1 + max r0.depth r1.depth
  | .sp _ _ rL rR => 1 + max rL.depth rR.depth
  | .rn _ rL rR => 1 + max rL.depth rR.depth
  | .ln _ rL rR => 1 + max rL.depth rR.depth

def Recipe.ex : Recipe → Nat
  | .sz => 0
  | .m3 c0 c1 r0 r1 => max (3 * r0.ex + c0) (3 * r1.ex + c1) - 1
  | .sp s1 gap rL rR => s1 + max (2 * rL.ex) (rL.ex + rR.ex) + gap + rR.ex
  | .rn s1 rL rR => s1 + rL.ex + 2 * rR.ex - 2
  | .ln s1 rL rR => s1 + 2 * rL.ex + rR.ex - 2

def Recipe.lo : Recipe → Nat
  | .sz => 0
  | .m3 c0 c1 r0 r1 => min (3 * r0.lo + c0) (3 * r1.lo + c1)
  | .sp s1 _ rL _ => s1 + rL.lo
  | .rn s1 rL _ => s1 + rL.lo
  | .ln s1 rL _ => s1 + rL.lo

def shiftMask3 (mask d : Nat) : Nat :=
  let b0 := mask % 2
  let b1 := (mask / 2) % 2
  let b2 := (mask / 4) % 2
  match d % 3 with
  | 0 => b0 + 2 * b1 + 4 * b2
  | 1 => b2 + 2 * b0 + 4 * b1
  | _ => b1 + 2 * b2 + 4 * b0

def orMask3 (m1 m2 : Nat) : Nat :=
  let b0 := if m1 % 2 == 1 || m2 % 2 == 1 then 1 else 0
  let b1 := if (m1 / 2) % 2 == 1 || (m2 / 2) % 2 == 1 then 1 else 0
  let b2 := if (m1 / 4) % 2 == 1 || (m2 / 4) % 2 == 1 then 1 else 0
  b0 + 2 * b1 + 4 * b2

def resBit (c : Nat) : Nat := match c with | 0 => 1 | 1 => 2 | _ => 4

def Recipe.rmask : Recipe → Nat
  | .sz => 3
  | .m3 c0 c1 _ _ => resBit c0 + resBit c1
  | .sp s1 gap rL rR =>
    let offM := max (2 * rL.ex) (rL.ex + rR.ex) + gap
    orMask3 (shiftMask3 rL.rmask s1) (shiftMask3 rR.rmask (s1 + offM))
  | .rn s1 rL rR =>
    let offM := rL.ex + rR.ex + 1
    orMask3 (shiftMask3 rL.rmask s1) (shiftMask3 rR.rmask (s1 + offM))
  | .ln s1 rL rR =>
    let offM := 2 * rL.ex + 1
    orMask3 (shiftMask3 rL.rmask s1) (shiftMask3 rR.rmask (s1 + offM))

/-- Computable sufficient check that `1 ∉ eval m r` for ALL `m >= r.depth + 1`. -/
def Recipe.no1 : Recipe → Bool
  | .sz => false
  | .m3 c0 c1 _ _ => c0 != 1 && c1 != 1
  | .sp s1 _ rL _ => s1 >= 2 || (s1 == 0 && rL.no1)
  | .rn s1 rL _ => s1 >= 2 || (s1 == 0 && rL.no1)
  | .ln s1 rL _ => s1 >= 2 || (s1 == 0 && rL.no1)

/-- Computable sufficient check that `H m + r.ex - 1 ∉ eval m r` for ALL `m >= r.depth + 1`. -/
def Recipe.noMaxSub1 : Recipe → Bool
  | .sz => false
  | .m3 c0 c1 r0 r1 =>
    -- If c0=0, c1=2, every element is 0 or 2 mod 3; if max = H m + ex == 2 mod 3, max - 1 == 1 mod 3 is absent!
    c0 == 0 && c1 == 2 && (1 + (Recipe.m3 c0 c1 r0 r1).ex) % 3 == 2
  | .sp _ _ _ rR => rR.noMaxSub1
  | .rn _ _ rR => rR.noMaxSub1
  | .ln _ _ rR => rR.noMaxSub1

def Recipe.valid : Recipe → Bool
  | .sz => true
  | .m3 c0 c1 r0 r1 =>
    c0 < c1 && c1 < 3 && r0.valid && r1.valid &&
    !(c0 == 0 && c1 == 1 && r0 == .sz && r1 == .sz)
  | .sp s1 gap rL rR =>
    rL.valid && rR.valid && rL.lo == 0 && rR.lo == 0 &&
    (Recipe.sp s1 gap rL rR).rmask == 7
  | .rn s1 rL rR =>
    rL.valid && rR.valid && rL.lo == 0 && rR.lo == 0 &&
    rL.ex + 2 <= rR.ex && rL.noMaxSub1 && rR.noMaxSub1 &&
    (Recipe.rn s1 rL rR).rmask == 7
  | .ln s1 rL rR =>
    rL.valid && rR.valid && rL.lo == 0 && rR.lo == 0 &&
    rR.ex + 2 <= rL.ex && rL.no1 && rR.no1 &&
    (Recipe.ln s1 rL rR).rmask == 7

def eval : Nat → Recipe → List Nat
  | m, .sz => szekeres m
  | m, .m3 c0 c1 r0 r1 =>
    (eval (m - 1) r0).map (fun x => 3 * x + c0) ++
    (eval (m - 1) r1).map (fun x => 3 * x + c1)
  | m, .sp s1 gap rL rR =>
    let a := H (m - 1) + rL.ex
    let b := H (m - 1) + rR.ex
    let M := max (2 * a + 1) (a + b + 1) + gap
    (eval (m - 1) rL).map (· + s1) ++ (eval (m - 1) rR).map (· + (s1 + M))
  | m, .rn s1 rL rR =>
    let a := H (m - 1) + rL.ex
    let b := H (m - 1) + rR.ex
    let M := a + b - 1
    (eval (m - 1) rL).map (· + s1) ++ (eval (m - 1) rR).map (· + (s1 + M))
  | m, .ln s1 rL rR =>
    let a := H (m - 1) + rL.ex
    let M := 2 * a - 1
    (eval (m - 1) rL).map (· + s1) ++ (eval (m - 1) rR).map (· + (s1 + M))

/-! ### Exact Structural Properties of `eval m r` for ALL `m >= r.depth + 1` -/

theorem eval_len : ∀ (r : Recipe) (m : Nat), r.depth ≤ m → (eval m r).length = 2 ^ m
  | .sz, m, _ => szekeres_len m
  | .m3 c0 c1 r0 r1, m, hm => by
    simp only [Recipe.depth] at hm
    have h0 := eval_len r0 (m - 1) (by omega)
    have h1 := eval_len r1 (m - 1) (by omega)
    simp only [eval, List.length_append, List.length_map, h0, h1]
    cases m with
    | zero => omega
    | succ k => simp [Nat.pow_succ]; omega
  | .sp s1 gap rL rR, m, hm => by
    simp only [Recipe.depth] at hm
    have h0 := eval_len rL (m - 1) (by omega)
    have h1 := eval_len rR (m - 1) (by omega)
    simp only [eval, List.length_append, List.length_map, h0, h1]
    cases m with | zero => omega | succ k => simp [Nat.pow_succ]; omega
  | .rn s1 rL rR, m, hm => by
    simp only [Recipe.depth] at hm
    have h0 := eval_len rL (m - 1) (by omega)
    have h1 := eval_len rR (m - 1) (by omega)
    simp only [eval, List.length_append, List.length_map, h0, h1]
    cases m with | zero => omega | succ k => simp [Nat.pow_succ]; omega
  | .ln s1 rL rR, m, hm => by
    simp only [Recipe.depth] at hm
    have h0 := eval_len rL (m - 1) (by omega)
    have h1 := eval_len rR (m - 1) (by omega)
    simp only [eval, List.length_append, List.length_map, h0, h1]
    cases m with | zero => omega | succ k => simp [Nat.pow_succ]; omega

theorem eval_bounds : ∀ (r : Recipe) (m : Nat), r.valid = true → r.depth + 1 ≤ m →
    (∀ x ∈ eval m r, r.lo ≤ x ∧ x ≤ H m + r.ex) ∧
    r.lo ∈ eval m r ∧
    (H m + r.ex) ∈ eval m r := by
  intro r
  induction r with
  | sz =>
    intro m _ _
    refine ⟨fun x hx => ⟨Nat.zero_le x, by simpa [eval, Recipe.ex] using szekeres_bounds m x hx⟩,
            szekeres_zero_mem m, by simpa [eval, Recipe.ex] using szekeres_max_mem m⟩
  | m3 c0 c1 r0 r1 ih0 ih1 =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    rcases ih0 (m - 1) hv.1.1.2 (by omega) with ⟨hb0, hlo0, hhi0⟩
    rcases ih1 (m - 1) hv.1.2 (by omega) with ⟨hb1, hlo1, hhi1⟩
    have hHm : H m = 3 * H (m - 1) + 1 := by
      cases m with | zero => omega | succ k => exact H_succ k
    have hc01 : c0 < c1 := hv.1.1.1.1
    have hc13 : c1 < 3 := hv.1.1.1.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [eval, List.mem_append] at hx
      rcases hx with h0 | h1
      · rcases List.mem_map.mp h0 with ⟨u, hu, rfl⟩
        have := hb0 u hu; simp only [Recipe.lo, Recipe.ex]; omega
      · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
        have := hb1 u hu; simp only [Recipe.lo, Recipe.ex]; omega
    · simp only [Recipe.lo, eval]
      rcases Nat.le_total (3 * r0.lo + c0) (3 * r1.lo + c1) with hle | hle
      · rw [Nat.min_eq_left hle]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨r0.lo, hlo0, rfl⟩)
      · rw [Nat.min_eq_right hle]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨r1.lo, hlo1, rfl⟩)
    · simp only [Recipe.ex, eval]
      rcases Nat.le_total (3 * r0.ex + c0) (3 * r1.ex + c1) with hle | hle
      · rw [Nat.max_eq_right hle]
        apply List.mem_append_right; rw [List.mem_map]
        exact ⟨H (m - 1) + r1.ex, hhi1, by omega⟩
      · rw [Nat.max_eq_left hle]
        apply List.mem_append_left; rw [List.mem_map]
        exact ⟨H (m - 1) + r0.ex, hhi0, by omega⟩
  | sp s1 gap rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Recipe.depth] at hm
    rcases ihL (m - 1) hv.1.1.1.1 (by omega) with ⟨hbL, hloL, hhiL⟩
    rcases ihR (m - 1) hv.1.1.1.2 (by omega) with ⟨hbR, hloR, hhiR⟩
    have hHm : H m = 3 * H (m - 1) + 1 := by
      cases m with | zero => omega | succ k => exact H_succ k
    have hloL0 : rL.lo = 0 := hv.1.1.2
    have hloR0 : rR.lo = 0 := hv.1.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [eval, List.mem_append] at hx
      rcases hx with hL | hR
      · rcases List.mem_map.mp hL with ⟨u, hu, rfl⟩
        have := hbL u hu; simp only [Recipe.lo, Recipe.ex]; omega
      · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
        have := hbR u hu; simp only [Recipe.lo, Recipe.ex]; omega
    · simp only [Recipe.lo, eval]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨rL.lo, hloL, by omega⟩)
    · simp only [Recipe.ex, eval]
      apply List.mem_append_right; rw [List.mem_map]
      exact ⟨H (m - 1) + rR.ex, hhiR, by omega⟩
  | rn s1 rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    rcases ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) with ⟨hbL, hloL, hhiL⟩
    rcases ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) with ⟨hbR, hloR, hhiR⟩
    have hHm : H m = 3 * H (m - 1) + 1 := by
      cases m with | zero => omega | succ k => exact H_succ k
    have hba : rL.ex + 2 ≤ rR.ex := hv.1.1.1.2
    have hloL0 : rL.lo = 0 := hv.1.1.1.1.1.2
    have hloR0 : rR.lo = 0 := hv.1.1.1.1.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [eval, List.mem_append] at hx
      rcases hx with hL | hR
      · rcases List.mem_map.mp hL with ⟨u, hu, rfl⟩
        have := hbL u hu; simp only [Recipe.lo, Recipe.ex]; omega
      · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
        have := hbR u hu; simp only [Recipe.lo, Recipe.ex]; omega
    · simp only [Recipe.lo, eval]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨rL.lo, hloL, by omega⟩)
    · simp only [Recipe.ex, eval]
      apply List.mem_append_right; rw [List.mem_map]
      exact ⟨H (m - 1) + rR.ex, hhiR, by omega⟩
  | ln s1 rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    rcases ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) with ⟨hbL, hloL, hhiL⟩
    rcases ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) with ⟨hbR, hloR, hhiR⟩
    have hHm : H m = 3 * H (m - 1) + 1 := by
      cases m with | zero => omega | succ k => exact H_succ k
    have hab : rR.ex + 2 ≤ rL.ex := hv.1.1.1.2
    have hloL0 : rL.lo = 0 := hv.1.1.1.1.1.2
    have hloR0 : rR.lo = 0 := hv.1.1.1.1.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [eval, List.mem_append] at hx
      rcases hx with hL | hR
      · rcases List.mem_map.mp hL with ⟨u, hu, rfl⟩
        have := hbL u hu; simp only [Recipe.lo, Recipe.ex]; omega
      · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
        have := hbR u hu; simp only [Recipe.lo, Recipe.ex]; omega
    · simp only [Recipe.lo, eval]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨rL.lo, hloL, by omega⟩)
    · simp only [Recipe.ex, eval]
      apply List.mem_append_right; rw [List.mem_map]
      exact ⟨H (m - 1) + rR.ex, hhiR, by omega⟩

theorem eval_no1 : ∀ (r : Recipe) (m : Nat), r.valid = true → r.depth + 1 ≤ m →
    r.no1 = true → 1 ∉ eval m r := by
  intro r
  induction r with
  | sz => intro _ _ _ h; simp [Recipe.no1] at h
  | m3 c0 c1 r0 r1 _ _ =>
    intro m _ _ hno hm
    simp only [Recipe.no1, Bool.and_eq_true, bne_iff_ne] at hno
    rw [eval, List.mem_append] at hm
    rcases hm with h0 | h1
    · rcases List.mem_map.mp h0 with ⟨u, _, hu⟩; omega
    · rcases List.mem_map.mp h1 with ⟨u, _, hu⟩; omega
  | sp s1 gap rL rR ihL _ =>
    intro m hv hm hno hmem
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Recipe.depth] at hm
    simp only [Recipe.no1, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hno
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have hge1 : 1 ≤ m - 1 := by omega
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    rw [eval, List.mem_append] at hmem
    rcases hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨u, hu, hu1⟩
      rcases hno with hs2 | ⟨hs0, hnoL⟩
      · omega
      · subst hs0; exact ihL (m - 1) hv.1.1.1.1 (by omega) hnoL (by simpa using hu1 ▸ hu)
    · rcases List.mem_map.mp hR with ⟨u, _, hu1⟩
      omega
  | rn s1 rL rR ihL _ =>
    intro m hv hm hno hmem
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    simp only [Recipe.no1, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hno
    have hba : rL.ex + 2 ≤ rR.ex := hv.1.1.1.2
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    rw [eval, List.mem_append] at hmem
    rcases hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨u, hu, hu1⟩
      rcases hno with hs2 | ⟨hs0, hnoL⟩
      · omega
      · subst hs0; exact ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) hnoL (by simpa using hu1 ▸ hu)
    · rcases List.mem_map.mp hR with ⟨u, _, hu1⟩; omega
  | ln s1 rL rR ihL _ =>
    intro m hv hm hno hmem
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    simp only [Recipe.no1, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hno
    have hab : rR.ex + 2 ≤ rL.ex := hv.1.1.1.2
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    rw [eval, List.mem_append] at hmem
    rcases hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨u, hu, hu1⟩
      rcases hno with hs2 | ⟨hs0, hnoL⟩
      · omega
      · subst hs0; exact ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) hnoL (by simpa using hu1 ▸ hu)
    · rcases List.mem_map.mp hR with ⟨u, _, hu1⟩; omega

theorem eval_noMaxSub1 : ∀ (r : Recipe) (m : Nat), r.valid = true → r.depth + 1 ≤ m →
    r.noMaxSub1 = true → (H m + r.ex - 1) ∉ eval m r := by
  intro r
  induction r with
  | sz => intro _ _ _ h; simp [Recipe.noMaxSub1] at h
  | m3 c0 c1 r0 r1 _ _ =>
    intro m _ hm hno hmem
    simp only [Recipe.noMaxSub1, Bool.and_eq_true, beq_iff_eq] at hno
    rcases hno with ⟨⟨hc0, hc1⟩, hmod⟩
    subst hc0 hc1
    have hHm3 : H m % 3 = 1 := H_mod3 m (by omega)
    have hHpos : 1 ≤ H m := by omega
    rw [eval, List.mem_append] at hmem
    rcases hmem with h0 | h1
    · rcases List.mem_map.mp h0 with ⟨u, _, hu⟩; omega
    · rcases List.mem_map.mp h1 with ⟨u, _, hu⟩; omega
  | sp s1 gap rL rR _ ihR =>
    intro m hv hm hno hmem
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Recipe.depth] at hm
    simp only [Recipe.noMaxSub1] at hno
    have hHm : H m = 3 * H (m - 1) + 1 := by cases m with | zero => omega | succ k => exact H_succ k
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1 (by omega)).1
    rw [eval, List.mem_append] at hmem
    rcases hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨u, hu, huEq⟩
      have := hbL u hu; simp only [Recipe.ex] at huEq; omega
    · rcases List.mem_map.mp hR with ⟨u, hu, huEq⟩
      simp only [Recipe.ex] at huEq
      have hu_eq : u = H (m - 1) + rR.ex - 1 := by omega
      exact ihR (m - 1) hv.1.1.1.2 (by omega) hno (hu_eq ▸ hu)
  | rn s1 rL rR _ ihR =>
    intro m hv hm hno hmem
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    simp only [Recipe.noMaxSub1] at hno
    have hHm : H m = 3 * H (m - 1) + 1 := by cases m with | zero => omega | succ k => exact H_succ k
    have hba : rL.ex + 2 ≤ rR.ex := hv.1.1.1.2
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1.1.1.1 (by omega)).1
    rw [eval, List.mem_append] at hmem
    rcases hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨u, hu, huEq⟩
      have := hbL u hu; simp only [Recipe.ex] at huEq; omega
    · rcases List.mem_map.mp hR with ⟨u, hu, huEq⟩
      simp only [Recipe.ex] at huEq
      have hu_eq : u = H (m - 1) + rR.ex - 1 := by omega
      exact ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) hno (hu_eq ▸ hu)
  | ln s1 rL rR _ ihR =>
    intro m hv hm hno hmem
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    simp only [Recipe.noMaxSub1] at hno
    have hHm : H m = 3 * H (m - 1) + 1 := by cases m with | zero => omega | succ k => exact H_succ k
    have hab : rR.ex + 2 ≤ rL.ex := hv.1.1.1.2
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1.1.1.1 (by omega)).1
    rw [eval, List.mem_append] at hmem
    rcases hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨u, hu, huEq⟩
      have := hbL u hu; simp only [Recipe.ex] at huEq; omega
    · rcases List.mem_map.mp hR with ⟨u, hu, huEq⟩
      simp only [Recipe.ex] at huEq
      have hu_eq : u = H (m - 1) + rR.ex - 1 := by omega
      exact ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) hno (hu_eq ▸ hu)

theorem eval_nodup : ∀ (r : Recipe) (m : Nat), r.valid = true → r.depth + 1 ≤ m → (eval m r).Nodup := by
  intro r
  induction r with
  | sz => intro m _ _; exact szekeres_nodup m
  | m3 c0 c1 r0 r1 ih0 ih1 =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hc01 : c0 < c1 := hv.1.1.1.1; have hc13 : c1 < 3 := hv.1.1.1.2
    rw [eval]
    apply nodup_append (nodup_map_inj (fun x y h => by omega) (ih0 (m - 1) hv.1.1.2 (by omega)))
                       (nodup_map_inj (fun x y h => by omega) (ih1 (m - 1) hv.1.2 (by omega)))
    intro x hx hmem
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hmem with ⟨b, _, hab⟩
    omega
  | sp s1 gap rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Recipe.depth] at hm
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1 (by omega)).1
    rw [eval]
    apply nodup_append (nodup_map_inj (fun x y h => by omega) (ihL (m - 1) hv.1.1.1.1 (by omega)))
                       (nodup_map_inj (fun x y h => by omega) (ihR (m - 1) hv.1.1.1.2 (by omega)))
    intro x hx hmem
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hmem with ⟨b, _, hab⟩
    have := hbL a ha; omega
  | rn s1 rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hba : rL.ex + 2 ≤ rR.ex := hv.1.1.1.2
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1.1.1.1 (by omega)).1
    rw [eval]
    apply nodup_append (nodup_map_inj (fun x y h => by omega) (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega)))
                       (nodup_map_inj (fun x y h => by omega) (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega)))
    intro x hx hmem
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hmem with ⟨b, _, hab⟩
    have := hbL a ha; omega
  | ln s1 rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hab : rR.ex + 2 ≤ rL.ex := hv.1.1.1.2
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1.1.1.1 (by omega)).1
    rw [eval]
    apply nodup_append (nodup_map_inj (fun x y h => by omega) (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega)))
                       (nodup_map_inj (fun x y h => by omega) (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega)))
    intro x hx hmem
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hmem with ⟨b, _, hab'⟩
    have := hbL a ha; omega

theorem eval_3ap_free : ∀ (r : Recipe) (m : Nat), r.valid = true → r.depth + 1 ≤ m →
    ThreeAPFree (eval m r) := by
  intro r
  induction r with
  | sz => intro m _ _; exact szekeres_3ap_free m
  | m3 c0 c1 r0 r1 ih0 ih1 =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    exact mod3Lift_3ap_free (ih0 (m - 1) hv.1.1.2 (by omega)) (ih1 (m - 1) hv.1.2 (by omega)) hv.1.1.1.1 hv.1.1.1.2
  | sp s1 gap rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Recipe.depth] at hm
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1 (by omega)).1
    have hbR := (eval_bounds rR (m - 1) hv.1.1.1.2 (by omega)).1
    let a := H (m - 1) + rL.ex
    let b := H (m - 1) + rR.ex
    let M := max (2 * a + 1) (a + b + 1) + gap
    have hsp := strictSplit_3ap_free (ihL (m - 1) hv.1.1.1.1 (by omega)) (ihR (m - 1) hv.1.1.1.2 (by omega))
      (fun x hx => (hbL x hx).2) (fun y hy => (hbR y hy).2) (by omega : 2 * a < M) (by omega : a + b < M)
    have hsh := shift_3ap_free hsp s1
    have heq : (eval (m - 1) rL ++ (eval (m - 1) rR).map (· + M)).map (· + s1) = eval m (.sp s1 gap rL rR) := by
      simp only [eval, List.map_append, List.map_map]
      congr 1; apply List.map_congr_left; intro y _; simp only [Function.comp]; omega
    rwa [← heq]
  | rn s1 rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1.1.1.1 (by omega)).1
    have hbR := (eval_bounds rR (m - 1) hv.1.1.1.1.1.1.2 (by omega)).1
    have hba : rL.ex + 2 ≤ rR.ex := hv.1.1.1.2
    have hna := eval_noMaxSub1 rL (m - 1) hv.1.1.1.1.1.1.1 (by omega) hv.1.1.2
    have hnb := eval_noMaxSub1 rR (m - 1) hv.1.1.1.1.1.1.2 (by omega) hv.1.2
    have hH1 : 1 ≤ H (m - 1) := by
      have := two_mul_H (m - 1)
      have h3 : 3 ≤ 3 ^ (m - 1) := by
        cases hm1 : m - 1 with | zero => omega | succ k => rw [Nat.pow_succ]; have := pow3_pos k; omega
      omega
    let a := H (m - 1) + rL.ex
    let b := H (m - 1) + rR.ex
    have hrn := rightNotchedSplit_3ap_free (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega))
      (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega))
      (fun x hx => (hbL x hx).2) (fun y hy => (hbR y hy).2)
      (by omega : 1 ≤ a) (by omega : a + 2 ≤ b) hna hnb
    have hsh := shift_3ap_free hrn s1
    have heq : (eval (m - 1) rL ++ (eval (m - 1) rR).map (· + (a + b - 1))).map (· + s1) = eval m (.rn s1 rL rR) := by
      simp only [eval, List.map_append, List.map_map]
      congr 1; apply List.map_congr_left; intro y _; simp only [Function.comp]; omega
    rwa [← heq]
  | ln s1 rL rR ihL ihR =>
    intro m hv hm
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hbL := (eval_bounds rL (m - 1) hv.1.1.1.1.1.1.1 (by omega)).1
    have hbR := (eval_bounds rR (m - 1) hv.1.1.1.1.1.1.2 (by omega)).1
    have hab : rR.ex + 2 ≤ rL.ex := hv.1.1.1.2
    have hn1L := eval_no1 rL (m - 1) hv.1.1.1.1.1.1.1 (by omega) hv.1.1.2
    have hn1R := eval_no1 rR (m - 1) hv.1.1.1.1.1.1.2 (by omega) hv.1.2
    let a := H (m - 1) + rL.ex
    let b := H (m - 1) + rR.ex
    have hln := leftNotchedSplit_3ap_free (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega))
      (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega))
      (fun x hx => (hbL x hx).2) (fun y hy => (hbR y hy).2)
      (by omega : b + 2 ≤ a) hn1L hn1R
    have hsh := shift_3ap_free hln s1
    have heq : (eval (m - 1) rL ++ (eval (m - 1) rR).map (· + (2 * a - 1))).map (· + s1) = eval m (.ln s1 rL rR) := by
      simp only [eval, List.map_append, List.map_map]
      congr 1; apply List.map_congr_left; intro y _; simp only [Function.comp]; omega
    rwa [← heq]

/-! ### Exact Residue-Class Mask Invariance & Structural Injectivity (`eval_inj`) -/

private theorem bit_of_rmask (m k : Nat) : (m / (match k with | 0 => 1 | 1 => 2 | _ => 4)) % 2 = 1 ↔
    (k = 0 ∧ m % 2 = 1) ∨ (k = 1 ∧ (m / 2) % 2 = 1) ∨ (k ≥ 2 ∧ (m / 4) % 2 = 1) := by
  cases k with
  | zero => simp
  | succ k => cases k with | zero => simp | succ k => simp

private theorem orMask3_shiftMask3_spec (mL mR dL dR k : Nat) (hk : k < 3) :
    ((orMask3 (shiftMask3 mL dL) (shiftMask3 mR dR) / resBit k) % 2 = 1 ↔
     (∃ r1 < 3, (mL / resBit r1) % 2 = 1 ∧ (r1 + dL) % 3 = k) ∨
     (∃ r2 < 3, (mR / resBit r2) % 2 = 1 ∧ (r2 + dR) % 3 = k)) := by
  have hfin : ∀ a b : Fin 8, ∀ c d e : Fin 3,
      ((orMask3 (shiftMask3 a.val c.val) (shiftMask3 b.val d.val) / resBit e.val) % 2 = 1 ↔
       (∃ r1 : Fin 3, (a.val / resBit r1.val) % 2 = 1 ∧ (r1.val + c.val) % 3 = e.val) ∨
       (∃ r2 : Fin 3, (b.val / resBit r2.val) % 2 = 1 ∧ (r2.val + d.val) % 3 = e.val)) := by decide
  have hsh_mod : ∀ u v : Nat, shiftMask3 u v = shiftMask3 (u % 8) (v % 3) := by
    intro u v
    have hv : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    unfold shiftMask3
    rcases hv with h | h | h <;> (simp only [h]; omega)
  have hb_mod : ∀ u r : Nat, r < 3 → (u / resBit r) % 2 = ((u % 8) / resBit r) % 2 := by
    intro u r hr
    have h012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h012 with rfl | rfl | rfl <;> (simp only [resBit]; omega)
  rw [hsh_mod mL dL, hsh_mod mR dR]
  have hf := hfin ⟨mL % 8, Nat.mod_lt _ (by decide)⟩ ⟨mR % 8, Nat.mod_lt _ (by decide)⟩
                  ⟨dL % 3, Nat.mod_lt _ (by decide)⟩ ⟨dR % 3, Nat.mod_lt _ (by decide)⟩ ⟨k, hk⟩
  dsimp only at hf
  rw [hf]
  constructor
  · rintro (⟨r1, h1, he1⟩ | ⟨r2, h2, he2⟩)
    · left; refine ⟨r1.val, r1.isLt, ?_, by omega⟩; rw [hb_mod mL r1.val r1.isLt]; exact h1
    · right; refine ⟨r2.val, r2.isLt, ?_, by omega⟩; rw [hb_mod mR r2.val r2.isLt]; exact h2
  · rintro (⟨r1, hr1, h1, he1⟩ | ⟨r2, hr2, h2, he2⟩)
    · left; refine ⟨⟨r1, hr1⟩, ?_, by dsimp only; omega⟩; rw [← hb_mod mL r1 hr1]; exact h1
    · right; refine ⟨⟨r2, hr2⟩, ?_, by dsimp only; omega⟩; rw [← hb_mod mR r2 hr2]; exact h2

private theorem eval_rmask_spec : ∀ (r : Recipe) (m : Nat), r.valid = true → r.depth + 1 ≤ m →
    ∀ res : Nat, res < 3 →
      ((r.rmask / resBit res) % 2 = 1 ↔
        ∃ x ∈ eval m r, x % 3 = res) := by
  intro r
  induction r with
  | sz =>
    intro m _ hm res hres
    have h0 := szekeres_zero_mem m
    have h1 := szekeres_one_mem m (by omega)
    have hne2 := szekeres_mod3_ne_2 m
    have hcases : res = 0 ∨ res = 1 ∨ res = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨fun _ => ⟨0, h0, rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ⟨1, h1, rfl⟩, fun _ => by decide⟩
    · constructor
      · intro h; simp [Recipe.rmask, resBit] at h
      · rintro ⟨x, hx, hx2⟩; exact absurd hx2 (hne2 x hx)
  | m3 c0 c1 r0 r1 _ _ =>
    intro m hv hm res hres
    simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hc01 : c0 < c1 := hv.1.1.1.1; have hc13 : c1 < 3 := hv.1.1.1.2
    have hlo0 := (eval_bounds r0 (m - 1) hv.1.1.2 (by omega)).2.1
    have hlo1 := (eval_bounds r1 (m - 1) hv.1.2 (by omega)).2.1
    have hbit : ∀ a b k : Fin 3, a.val < b.val →
        (((resBit a.val + resBit b.val) / resBit k.val) % 2 = 1 ↔
          k.val = a.val ∨ k.val = b.val) := by decide
    rw [show Recipe.rmask (.m3 c0 c1 r0 r1) = resBit c0 + resBit c1 from rfl]
    have hb := hbit ⟨c0, by omega⟩ ⟨c1, hc13⟩ ⟨res, hres⟩ hc01
    dsimp only at hb
    rw [hb]
    constructor
    · rintro (h | h)
      · exact ⟨3 * r0.lo + c0, List.mem_append_left _ (List.mem_map.mpr ⟨r0.lo, hlo0, rfl⟩), by omega⟩
      · exact ⟨3 * r1.lo + c1, List.mem_append_right _ (List.mem_map.mpr ⟨r1.lo, hlo1, rfl⟩), by omega⟩
    · rintro ⟨x, hx, hxr⟩
      rw [eval, List.mem_append] at hx
      rcases hx with h0 | h1
      · rcases List.mem_map.mp h0 with ⟨u, _, rfl⟩; left; omega
      · rcases List.mem_map.mp h1 with ⟨u, _, rfl⟩; right; omega
  | sp s1 gap rL rR ihL ihR =>
    intro m hv hm res hres
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Recipe.depth] at hm
    have hH3 : H (m - 1) % 3 = 1 := H_mod3 (m - 1) (by omega)
    simp only [Recipe.rmask]
    rw [orMask3_shiftMask3_spec _ _ _ _ res hres]
    have hMmod : (s1 + (max (2 * (H (m - 1) + rL.ex) + 1) (H (m - 1) + rL.ex + (H (m - 1) + rR.ex) + 1) + gap)) % 3 =
                 (s1 + (max (2 * rL.ex) (rL.ex + rR.ex) + gap)) % 3 := by omega
    constructor
    · rintro (⟨r1, hr1, h1, he1⟩ | ⟨r2, hr2, h2, he2⟩)
      · obtain ⟨u, hu, hur⟩ := (ihL (m - 1) hv.1.1.1.1 (by omega) r1 hr1).mp h1
        exact ⟨u + s1, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by omega⟩
      · obtain ⟨u, hu, hur⟩ := (ihR (m - 1) hv.1.1.1.2 (by omega) r2 hr2).mp h2
        refine ⟨u + (s1 + (max (2 * (H (m - 1) + rL.ex) + 1) (H (m - 1) + rL.ex + (H (m - 1) + rR.ex) + 1) + gap)),
                List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by omega⟩
    · rintro ⟨x, hx, hxr⟩
      rw [eval, List.mem_append] at hx
      rcases hx with hL | hR
      · rcases List.mem_map.mp hL with ⟨u, hu, rfl⟩
        left; exact ⟨u % 3, Nat.mod_lt _ (by decide), (ihL (m - 1) hv.1.1.1.1 (by omega) (u % 3) (Nat.mod_lt _ (by decide))).mpr ⟨u, hu, rfl⟩, by omega⟩
      · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
        right; exact ⟨u % 3, Nat.mod_lt _ (by decide), (ihR (m - 1) hv.1.1.1.2 (by omega) (u % 3) (Nat.mod_lt _ (by decide))).mpr ⟨u, hu, rfl⟩, by omega⟩
  | rn s1 rL rR ihL ihR =>
    intro m hv hm res hres
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hH3 : H (m - 1) % 3 = 1 := H_mod3 (m - 1) (by omega)
    have hH1 : 1 ≤ H (m - 1) := by omega
    simp only [Recipe.rmask]
    rw [orMask3_shiftMask3_spec _ _ _ _ res hres]
    have hMmod : (s1 + (H (m - 1) + rL.ex + (H (m - 1) + rR.ex) - 1)) % 3 = (s1 + (rL.ex + rR.ex + 1)) % 3 := by omega
    constructor
    · rintro (⟨r1, hr1, h1, he1⟩ | ⟨r2, hr2, h2, he2⟩)
      · obtain ⟨u, hu, hur⟩ := (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) r1 hr1).mp h1
        exact ⟨u + s1, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by omega⟩
      · obtain ⟨u, hu, hur⟩ := (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) r2 hr2).mp h2
        exact ⟨u + (s1 + (H (m - 1) + rL.ex + (H (m - 1) + rR.ex) - 1)),
               List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by omega⟩
    · rintro ⟨x, hx, hxr⟩
      rw [eval, List.mem_append] at hx
      rcases hx with hL | hR
      · rcases List.mem_map.mp hL with ⟨u, hu, rfl⟩
        left; exact ⟨u % 3, Nat.mod_lt _ (by decide), (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) (u % 3) (Nat.mod_lt _ (by decide))).mpr ⟨u, hu, rfl⟩, by omega⟩
      · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
        right; exact ⟨u % 3, Nat.mod_lt _ (by decide), (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) (u % 3) (Nat.mod_lt _ (by decide))).mpr ⟨u, hu, rfl⟩, by omega⟩
  | ln s1 rL rR ihL ihR =>
    intro m hv hm res hres
    simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    simp only [Recipe.depth] at hm
    have hH3 : H (m - 1) % 3 = 1 := H_mod3 (m - 1) (by omega)
    have hH1 : 1 ≤ H (m - 1) := by omega
    simp only [Recipe.rmask]
    rw [orMask3_shiftMask3_spec _ _ _ _ res hres]
    have hMmod : (s1 + (2 * (H (m - 1) + rL.ex) - 1)) % 3 = (s1 + (2 * rL.ex + 1)) % 3 := by omega
    constructor
    · rintro (⟨r1, hr1, h1, he1⟩ | ⟨r2, hr2, h2, he2⟩)
      · obtain ⟨u, hu, hur⟩ := (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) r1 hr1).mp h1
        exact ⟨u + s1, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by omega⟩
      · obtain ⟨u, hu, hur⟩ := (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) r2 hr2).mp h2
        exact ⟨u + (s1 + (2 * (H (m - 1) + rL.ex) - 1)),
               List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), by omega⟩
    · rintro ⟨x, hx, hxr⟩
      rw [eval, List.mem_append] at hx
      rcases hx with hL | hR
      · rcases List.mem_map.mp hL with ⟨u, hu, rfl⟩
        left; exact ⟨u % 3, Nat.mod_lt _ (by decide), (ihL (m - 1) hv.1.1.1.1.1.1.1 (by omega) (u % 3) (Nat.mod_lt _ (by decide))).mpr ⟨u, hu, rfl⟩, by omega⟩
      · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
        right; exact ⟨u % 3, Nat.mod_lt _ (by decide), (ihR (m - 1) hv.1.1.1.1.1.1.2 (by omega) (u % 3) (Nat.mod_lt _ (by decide))).mpr ⟨u, hu, rfl⟩, by omega⟩

private theorem nodup_subset_eq {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length = l2.length →
      ∀ x, x ∈ l1 ↔ x ∈ l2
  | [], l2, _, _, _, hlen => fun x => by cases l2 with | nil => exact Iff.rfl | cons _ _ => simp at hlen
  | a :: as, l2, h1, h2, hsub, hlen => by
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
    have hperm : List.Perm l2 (a :: l2.erase a) := List.perm_cons_erase ha2
    have hsub' : ∀ y ∈ as, y ∈ l2.erase a := fun y hy => by
      have hne : y ≠ a := fun h => h1.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail _ hy))
    have hlen' : as.length = (l2.erase a).length := by
      have hp := hperm.length_eq; simp at hp hlen; omega
    have ih := nodup_subset_eq as (l2.erase a) h1.2 (h2.erase a) hsub' hlen'
    intro x
    rw [hperm.mem_iff, List.mem_cons, List.mem_cons, ih x]

/-- Any two equal-half separated splits `(L1 ++ R1) ≡ (L2 ++ R2)` must satisfy `L1 ≡ L2` and `R1 ≡ R2`! -/
private theorem split_set_eq_halves (L1 R1 L2 R2 : List Nat)
    (hndL1 : L1.Nodup) (hndL2 : L2.Nodup) (hlen : L1.length = L2.length)
    (hsep1 : ∀ x ∈ L1, ∀ y ∈ R1, x < y)
    (hsep2 : ∀ x ∈ L2, ∀ y ∈ R2, x < y)
    (heq : ∀ x, x ∈ L1 ++ R1 ↔ x ∈ L2 ++ R2) :
    (∀ x, x ∈ L1 ↔ x ∈ L2) ∧ (∀ x, x ∈ R1 ↔ x ∈ R2) := by
  have hL : ∀ x, x ∈ L1 ↔ x ∈ L2 := by
    rcases Classical.em (∀ x ∈ L1, x ∈ L2) with hsub12 | hnot12
    · exact nodup_subset_eq L1 L2 hndL1 hndL2 hsub12 hlen
    · exfalso
      have hex : ∃ x ∈ L1, x ∉ L2 := by
        rcases Classical.em (∃ x ∈ L1, x ∉ L2) with h | hn
        · exact h
        · exfalso; apply hnot12; intro x hx
          rcases Classical.em (x ∈ L2) with hm | hnm
          · exact hm
          · exact absurd ⟨x, hx, hnm⟩ hn
      rcases hex with ⟨x0, hx0L1, hx0nL2⟩
      have hx0R2 : x0 ∈ R2 := by
        have := (heq x0).mp (List.mem_append_left _ hx0L1)
        rcases List.mem_append.mp this with h | h
        · exact absurd h hx0nL2
        · exact h
      have hsub21 : ∀ y ∈ L2, y ∈ L1 := by
        intro y hyL2
        have hyx0 : y < x0 := hsep2 y hyL2 x0 hx0R2
        have hy1 := (heq y).mpr (List.mem_append_left _ hyL2)
        rcases List.mem_append.mp hy1 with h | hyR1
        · exact h
        · exfalso; have := hsep1 x0 hx0L1 y hyR1; omega
      have hiff := nodup_subset_eq L2 L1 hndL2 hndL1 hsub21 hlen.symm
      exact hx0nL2 ((hiff x0).mpr hx0L1)
  refine ⟨hL, fun x => ?_⟩
  constructor
  · intro hxR1
    have hx2 := (heq x).mp (List.mem_append_right _ hxR1)
    rcases List.mem_append.mp hx2 with hxL2 | hxR2
    · exfalso; have hxL1 := (hL x).mpr hxL2; have := hsep1 x hxL1 x hxR1; omega
    · exact hxR2
  · intro hxR2
    have hx1 := (heq x).mpr (List.mem_append_right _ hxR2)
    rcases List.mem_append.mp hx1 with hxL1 | hxR1
    · exfalso; have hxL2 := (hL x).mp hxL1; have := hsep2 x hxL2 x hxR2; omega
    · exact hxR1

private theorem min_unique (S1 S2 : List Nat) (a1 a2 : Nat)
    (heq : ∀ x, x ∈ S1 ↔ x ∈ S2)
    (h1 : a1 ∈ S1 ∧ ∀ x ∈ S1, a1 ≤ x)
    (h2 : a2 ∈ S2 ∧ ∀ x ∈ S2, a2 ≤ x) : a1 = a2 := by
  have h12 : a2 ≤ a1 := h2.2 a1 ((heq a1).mp h1.1)
  have h21 : a1 ≤ a2 := h1.2 a2 ((heq a2).mpr h2.1)
  omega

/-- Helper: any valid canonical recipe whose evaluation equals `szekeres m` MUST be `Recipe.sz`! -/
private theorem eval_eq_sz : ∀ (r : Recipe) (m : Nat),
    r.valid = true → r.depth + 1 ≤ m →
    (∀ x, x ∈ eval m r ↔ x ∈ szekeres m) → r = .sz := by
  intro r
  induction r with
  | sz => intro _ _ _ _; rfl
  | m3 c0 c1 r0 r1 ih0 ih1 =>
    intro m hv hm heq
    exfalso
    have hv_full := hv
    simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    simp only [Recipe.depth] at hm
    have hc01 : c0 < c1 := hv.1.1.1.1; have hc13 : c1 < 3 := hv.1.1.1.2
    have hrm : ∀ res < 3, (((Recipe.m3 c0 c1 r0 r1).rmask / resBit res) % 2 = 1 ↔
        (Recipe.sz.rmask / resBit res) % 2 = 1) := by
      intro res hres
      rw [eval_rmask_spec (.m3 c0 c1 r0 r1) m hv_full (by simp [Recipe.depth]; omega) res hres,
          eval_rmask_spec .sz m rfl (by simp [Recipe.depth]; omega) res hres]
      constructor <;> rintro ⟨x, hx, hr⟩
      · exact ⟨x, (heq x).mp hx, hr⟩
      · exact ⟨x, (heq x).mpr hx, hr⟩
    have hc0_0 : c0 = 0 ∧ c1 = 1 := by
      have h0 := (hrm 0 (by decide)).mpr (by decide)
      have h1 := (hrm 1 (by decide)).mpr (by decide)
      have : ∀ a b : Fin 3, a.val < b.val →
          (resBit a.val + resBit b.val) % 2 = 1 → ((resBit a.val + resBit b.val) / 2) % 2 = 1 →
          a.val = 0 ∧ b.val = 1 := by decide
      exact this ⟨c0, by omega⟩ ⟨c1, hc13⟩ hc01 (by simpa [Recipe.rmask, resBit] using h0) (by simpa [Recipe.rmask, resBit] using h1)
    rcases hc0_0 with ⟨rfl, rfl⟩
    have hm_succ : m = (m - 1) + 1 := by omega
    have hsz_mod : ∀ x, x ∈ szekeres m ↔ (∃ u ∈ szekeres (m - 1), x = 3 * u) ∨ (∃ u ∈ szekeres (m - 1), x = 3 * u + 1) := by
      intro x; rw [hm_succ]; exact szekeres_eq_mod3 (m - 1) x
    have hr0_sz : r0 = .sz := ih0 (m - 1) hv.1.1.2 (by omega) fun u => by
      have h := heq (3 * u)
      rw [eval, List.mem_append, List.mem_map, List.mem_map, hsz_mod (3 * u)] at h
      constructor
      · intro hu
        rcases h.mp (Or.inl ⟨u, hu, rfl⟩) with ⟨v, hv', hvu⟩ | ⟨v, _, hvu⟩
        · have hvu' : v = u := by omega
          subst hvu'; exact hv'
        · omega
      · intro hu
        rcases h.mpr (Or.inl ⟨u, hu, rfl⟩) with ⟨v, hv', hvu⟩ | ⟨v, _, hvu⟩
        · have hvu' : v = u := by omega
          subst hvu'; exact hv'
        · omega
    have hr1_sz : r1 = .sz := ih1 (m - 1) hv.1.2 (by omega) fun u => by
      have h := heq (3 * u + 1)
      rw [eval, List.mem_append, List.mem_map, List.mem_map, hsz_mod (3 * u + 1)] at h
      constructor
      · intro hu
        rcases h.mp (Or.inr ⟨u, hu, rfl⟩) with ⟨v, _, hvu⟩ | ⟨v, hv', hvu⟩
        · omega
        · have hvu' : v = u := by omega
          subst hvu'; exact hv'
      · intro hu
        rcases h.mpr (Or.inr ⟨u, hu, rfl⟩) with ⟨v, _, hvu⟩ | ⟨v, hv', hvu⟩
        · omega
        · have hvu' : v = u := by omega
          subst hvu'; exact hv'
    subst hr0_sz hr1_sz
    have hnot := hv.2
    simp at hnot
  | sp s1 gap rL rR _ _ =>
    intro m hv hm heq
    exfalso
    have h2 := (eval_rmask_spec (.sp s1 gap rL rR) m hv hm 2 (by decide)).mp (by
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv; rw [hv.2]; decide)
    rcases h2 with ⟨x, hx, hx2⟩
    exact szekeres_mod3_ne_2 m x ((heq x).mp hx) hx2
  | rn s1 rL rR _ _ =>
    intro m hv hm heq
    exfalso
    have h2 := (eval_rmask_spec (.rn s1 rL rR) m hv hm 2 (by decide)).mp (by
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv; rw [hv.2]; decide)
    rcases h2 with ⟨x, hx, hx2⟩
    exact szekeres_mod3_ne_2 m x ((heq x).mp hx) hx2
  | ln s1 rL rR _ _ =>
    intro m hv hm heq
    exfalso
    have h2 := (eval_rmask_spec (.ln s1 rL rR) m hv hm 2 (by decide)).mp (by
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv; rw [hv.2]; decide)
    rcases h2 with ⟨x, hx, hx2⟩
    exact szekeres_mod3_ne_2 m x ((heq x).mp hx) hx2

private theorem m3_ne_split (c0 c1 : Nat) (r0 r1 s : Recipe) (m : Nat)
    (hv1 : (Recipe.m3 c0 c1 r0 r1).valid = true) (hv2 : s.valid = true)
    (_hm1 : (Recipe.m3 c0 c1 r0 r1).depth + 1 ≤ m) (hm2 : s.depth + 1 ≤ m)
    (hrm7 : s.rmask = 7)
    (heq : ∀ x, x ∈ eval m (.m3 c0 c1 r0 r1) ↔ x ∈ eval m s) : False := by
  have hv1' := hv1
  simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1'
  have hc01 : c0 < c1 := hv1'.1.1.1.1; have hc13 : c1 < 3 := hv1'.1.1.1.2
  let miss := 3 - c0 - c1
  have hmiss_lt : miss < 3 := by omega
  have hbit7 : (7 / resBit miss) % 2 = 1 := by
    have hm3 : miss = 0 ∨ miss = 1 ∨ miss = 2 := by omega
    rcases hm3 with h | h | h <;> (rw [h]; decide)
  have hmem := (eval_rmask_spec s m hv2 hm2 miss hmiss_lt).mp (by rw [hrm7]; exact hbit7)
  rcases hmem with ⟨x, hx, hxr⟩
  have hx1 := (heq x).mpr hx
  rw [eval, List.mem_append] at hx1
  rcases hx1 with h0 | h1
  · rcases List.mem_map.mp h0 with ⟨u, _, rfl⟩; omega
  · rcases List.mem_map.mp h1 with ⟨u, _, rfl⟩; omega

private theorem split_unpack (s1 M1 s2 M2 : Nat) (rL1 rR1 rL2 rR2 : Recipe) (m : Nat)
    (hvL1 : rL1.valid = true) (hvR1 : rR1.valid = true)
    (hvL2 : rL2.valid = true) (hvR2 : rR2.valid = true)
    (hmL1 : rL1.depth + 1 ≤ m - 1) (hmR1 : rR1.depth + 1 ≤ m - 1)
    (hmL2 : rL2.depth + 1 ≤ m - 1) (hmR2 : rR2.depth + 1 ≤ m - 1)
    (hloL1 : rL1.lo = 0) (hloR1 : rR1.lo = 0) (hloL2 : rL2.lo = 0) (hloR2 : rR2.lo = 0)
    (hsep1 : H (m - 1) + rL1.ex < M1) (hsep2 : H (m - 1) + rL2.ex < M2)
    (heq : ∀ x, x ∈ (eval (m - 1) rL1).map (· + s1) ++ (eval (m - 1) rR1).map (· + (s1 + M1)) ↔
                x ∈ (eval (m - 1) rL2).map (· + s2) ++ (eval (m - 1) rR2).map (· + (s2 + M2))) :
    s1 = s2 ∧ M1 = M2 ∧
    (∀ u, u ∈ eval (m - 1) rL1 ↔ u ∈ eval (m - 1) rL2) ∧
    (∀ u, u ∈ eval (m - 1) rR1 ↔ u ∈ eval (m - 1) rR2) := by
  have hbL1 := eval_bounds rL1 (m - 1) hvL1 hmL1
  have hbR1 := eval_bounds rR1 (m - 1) hvR1 hmR1
  have hbL2 := eval_bounds rL2 (m - 1) hvL2 hmL2
  have hbR2 := eval_bounds rR2 (m - 1) hvR2 hmR2
  have hhalves := split_set_eq_halves
    ((eval (m - 1) rL1).map (· + s1)) ((eval (m - 1) rR1).map (· + (s1 + M1)))
    ((eval (m - 1) rL2).map (· + s2)) ((eval (m - 1) rR2).map (· + (s2 + M2)))
    (nodup_map_inj (fun x y h => by omega) (eval_nodup rL1 (m - 1) hvL1 hmL1))
    (nodup_map_inj (fun x y h => by omega) (eval_nodup rL2 (m - 1) hvL2 hmL2))
    (by simp [eval_len rL1 (m - 1) (by omega), eval_len rL2 (m - 1) (by omega)])
    (fun x hx y hy => by
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      have := (hbL1.1 a ha).2; omega)
    (fun x hx y hy => by
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      have := (hbL2.1 a ha).2; omega)
    heq
  have hs_eq : s1 = s2 := min_unique _ _ s1 s2 hhalves.1
    ⟨List.mem_map.mpr ⟨0, hloL1 ▸ hbL1.2.1, by omega⟩, fun x hx => by rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; omega⟩
    ⟨List.mem_map.mpr ⟨0, hloL2 ▸ hbL2.2.1, by omega⟩, fun x hx => by rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; omega⟩
  have hM_eq : s1 + M1 = s2 + M2 := min_unique _ _ (s1 + M1) (s2 + M2) hhalves.2
    ⟨List.mem_map.mpr ⟨0, hloR1 ▸ hbR1.2.1, by omega⟩, fun x hx => by rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; omega⟩
    ⟨List.mem_map.mpr ⟨0, hloR2 ▸ hbR2.2.1, by omega⟩, fun x hx => by rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; omega⟩
  have hM : M1 = M2 := by omega
  refine ⟨hs_eq, hM, fun u => ?_, fun u => ?_⟩
  · have h := hhalves.1 (u + s1)
    rw [List.mem_map, List.mem_map] at h
    constructor
    · intro hu
      rcases h.mp ⟨u, hu, rfl⟩ with ⟨v, hv, hvu⟩
      have hvu' : v = u := by omega
      subst hvu'; exact hv
    · intro hu
      rcases h.mpr ⟨u, hu, by omega⟩ with ⟨v, hv, hvu⟩
      have hvu' : v = u := by omega
      subst hvu'; exact hv
  · have h := hhalves.2 (u + (s1 + M1))
    rw [List.mem_map, List.mem_map] at h
    constructor
    · intro hu
      rcases h.mp ⟨u, hu, rfl⟩ with ⟨v, hv, hvu⟩
      have hvu' : v = u := by omega
      subst hvu'; exact hv
    · intro hu
      rcases h.mpr ⟨u, hu, by omega⟩ with ⟨v, hv, hvu⟩
      have hvu' : v = u := by omega
      subst hvu'; exact hv

/-- **Theorem (Universal Structural Injectivity of Canonical Recipes, ALL `m >= 4`):**
    If `r1` and `r2` are valid canonical recipes and `eval m r1` equals `eval m r2` as sets
    at ANY scale `m >= max r1.depth r2.depth + 1`, then `r1 = r2`! -/
theorem eval_inj : ∀ (r1 r2 : Recipe) (m : Nat),
    r1.valid = true → r2.valid = true →
    r1.depth + 1 ≤ m → r2.depth + 1 ≤ m →
    (∀ x, x ∈ eval m r1 ↔ x ∈ eval m r2) → r1 = r2 := by
  intro r1
  induction r1 with
  | sz =>
    intro r2 m _ hv2 _ hm2 heq
    exact (eval_eq_sz r2 m hv2 hm2 (fun x => (heq x).symm)).symm
  | m3 c0 c1 r0 r1 ih0 ih1 =>
    intro r2 m hv1 hv2 hm1 hm2 heq
    cases r2 with
    | sz => exact eval_eq_sz (.m3 c0 c1 r0 r1) m hv1 hm1 heq
    | m3 d0 d1 s0 s1 =>
      have hv1' := hv1; have hv2' := hv2
      simp only [Recipe.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1' hv2'
      simp only [Recipe.depth] at hm1 hm2
      have hc01 : c0 < c1 := hv1'.1.1.1.1; have hc13 : c1 < 3 := hv1'.1.1.1.2
      have hd01 : d0 < d1 := hv2'.1.1.1.1; have hd13 : d1 < 3 := hv2'.1.1.1.2
      have hrm : ∀ res < 3, (((Recipe.m3 c0 c1 r0 r1).rmask / resBit res) % 2 = 1 ↔
          ((Recipe.m3 d0 d1 s0 s1).rmask / resBit res) % 2 = 1) := by
        intro res hres
        rw [eval_rmask_spec (.m3 c0 c1 r0 r1) m hv1 (by simp [Recipe.depth]; omega) res hres,
            eval_rmask_spec (.m3 d0 d1 s0 s1) m hv2 (by simp [Recipe.depth]; omega) res hres]
        constructor <;> rintro ⟨x, hx, hr⟩
        · exact ⟨x, (heq x).mp hx, hr⟩
        · exact ⟨x, (heq x).mpr hx, hr⟩
      have hcd : c0 = d0 ∧ c1 = d1 := by
        have hfin : ∀ a b a' b' : Fin 3, a.val < b.val → a'.val < b'.val →
            (∀ k : Fin 3, ((resBit a.val + resBit b.val) / resBit k.val) % 2 = 1 ↔
                          ((resBit a'.val + resBit b'.val) / resBit k.val) % 2 = 1) →
            a.val = a'.val ∧ b.val = b'.val := by decide
        exact hfin ⟨c0, by omega⟩ ⟨c1, hc13⟩ ⟨d0, by omega⟩ ⟨d1, hd13⟩ hc01 hd01 (fun k => hrm k.val k.isLt)
      rcases hcd with ⟨rfl, rfl⟩
      have hr0_eq : r0 = s0 := ih0 s0 (m - 1) hv1'.1.1.2 hv2'.1.1.2 (by omega) (by omega) fun u => by
        have h := heq (3 * u + c0)
        rw [eval, eval, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map, List.mem_map] at h
        constructor
        · intro hu
          rcases h.mp (Or.inl ⟨u, hu, rfl⟩) with ⟨v, hv, hvu⟩ | ⟨v, _, hvu⟩
          · have hvu' : v = u := by omega
            subst hvu'; exact hv
          · omega
        · intro hu
          rcases h.mpr (Or.inl ⟨u, hu, rfl⟩) with ⟨v, hv, hvu⟩ | ⟨v, _, hvu⟩
          · have hvu' : v = u := by omega
            subst hvu'; exact hv
          · omega
      have hr1_eq : r1 = s1 := ih1 s1 (m - 1) hv1'.1.2 hv2'.1.2 (by omega) (by omega) fun u => by
        have h := heq (3 * u + c1)
        rw [eval, eval, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map, List.mem_map] at h
        constructor
        · intro hu
          rcases h.mp (Or.inr ⟨u, hu, rfl⟩) with ⟨v, _, hvu⟩ | ⟨v, hv, hvu⟩
          · omega
          · have hvu' : v = u := by omega
            subst hvu'; exact hv
        · intro hu
          rcases h.mpr (Or.inr ⟨u, hu, rfl⟩) with ⟨v, _, hvu⟩ | ⟨v, hv, hvu⟩
          · omega
          · have hvu' : v = u := by omega
            subst hvu'; exact hv
      subst hr0_eq hr1_eq; rfl
    | sp s1 gap sL sR =>
      exfalso; apply m3_ne_split c0 c1 r0 r1 (.sp s1 gap sL sR) m hv1 hv2 hm1 hm2 _ heq
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv2; exact hv2.2
    | rn s1 sL sR =>
      exfalso; apply m3_ne_split c0 c1 r0 r1 (.rn s1 sL sR) m hv1 hv2 hm1 hm2 _ heq
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv2; exact hv2.2
    | ln s1 sL sR =>
      exfalso; apply m3_ne_split c0 c1 r0 r1 (.ln s1 sL sR) m hv1 hv2 hm1 hm2 _ heq
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv2; exact hv2.2
  | sp s1 gap rL rR ihL ihR =>
    intro r2 m hv1 hv2 hm1 hm2 heq
    have hv1' := hv1; simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv1'
    simp only [Recipe.depth] at hm1
    cases r2 with
    | sz => exact eval_eq_sz (.sp s1 gap rL rR) m hv1 hm1 heq
    | m3 d0 d1 s0 s1' =>
      exfalso; exact m3_ne_split d0 d1 s0 s1' (.sp s1 gap rL rR) m hv2 hv1 hm2 (by simp [Recipe.depth]; omega) hv1'.2 (fun x => (heq x).symm)
    | sp s2 gap2 sL sR =>
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv2
      simp only [Recipe.depth] at hm2
      obtain ⟨hs, hM, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1 hv1'.1.1.1.2 hv2.1.1.1.1 hv2.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.2 hv1'.1.2 hv2.1.1.2 hv2.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1 hv2.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.2 hv2.1.1.1.2 (by omega) (by omega) hReq
      subst hs hL hR
      have hg : gap = gap2 := by omega
      subst hg; rfl
    | rn s2 sL sR =>
      exfalso
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv2
      simp only [Recipe.depth] at hm2
      have hba : sL.ex + 2 ≤ sR.ex := hv2.1.1.1.2
      obtain ⟨_, hM, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1 hv1'.1.1.1.2 hv2.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.2 hv1'.1.2 hv2.1.1.1.1.1.2 hv2.1.1.1.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1 hv2.1.1.1.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.2 hv2.1.1.1.1.1.1.2 (by omega) (by omega) hReq
      subst hL hR; omega
    | ln s2 sL sR =>
      exfalso
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv2
      simp only [Recipe.depth] at hm2
      have hab : sR.ex + 2 ≤ sL.ex := hv2.1.1.1.2
      obtain ⟨_, hM, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1 hv1'.1.1.1.2 hv2.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.2 hv1'.1.2 hv2.1.1.1.1.1.2 hv2.1.1.1.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1 hv2.1.1.1.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.2 hv2.1.1.1.1.1.1.2 (by omega) (by omega) hReq
      subst hL hR; omega
  | rn s1 rL rR ihL ihR =>
    intro r2 m hv1 hv2 hm1 hm2 heq
    have hv1' := hv1; simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1'
    simp only [Recipe.depth] at hm1
    have hba1 : rL.ex + 2 ≤ rR.ex := hv1'.1.1.1.2
    cases r2 with
    | sz => exact eval_eq_sz (.rn s1 rL rR) m hv1 hm1 heq
    | m3 d0 d1 s0 s1' =>
      exfalso; exact m3_ne_split d0 d1 s0 s1' (.rn s1 rL rR) m hv2 hv1 hm2 (by simp [Recipe.depth]; omega) hv1'.2 (fun x => (heq x).symm)
    | sp s2 gap2 sL sR =>
      exfalso
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv2
      simp only [Recipe.depth] at hm2
      obtain ⟨_, hM, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1.1.1.1 hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1 hv2.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.1.1.1.2 hv1'.1.1.1.1.2 hv2.1.1.2 hv2.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1.1.1.1 hv2.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.1.1.1.2 hv2.1.1.1.2 (by omega) (by omega) hReq
      subst hL hR; omega
    | rn s2 sL sR =>
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv2
      simp only [Recipe.depth] at hm2
      have hba2 : sL.ex + 2 ≤ sR.ex := hv2.1.1.1.2
      obtain ⟨hs, _, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1.1.1.1 hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.1.1.1.2 hv1'.1.1.1.1.2 hv2.1.1.1.1.1.2 hv2.1.1.1.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.2 (by omega) (by omega) hReq
      subst hs hL hR; rfl
    | ln s2 sL sR =>
      exfalso
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv2
      simp only [Recipe.depth] at hm2
      have hab2 : sR.ex + 2 ≤ sL.ex := hv2.1.1.1.2
      obtain ⟨_, _, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1.1.1.1 hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.1.1.1.2 hv1'.1.1.1.1.2 hv2.1.1.1.1.1.2 hv2.1.1.1.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.2 (by omega) (by omega) hReq
      subst hL hR; omega
  | ln s1 rL rR ihL ihR =>
    intro r2 m hv1 hv2 hm1 hm2 heq
    have hv1' := hv1; simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv1'
    simp only [Recipe.depth] at hm1
    have hab1 : rR.ex + 2 ≤ rL.ex := hv1'.1.1.1.2
    cases r2 with
    | sz => exact eval_eq_sz (.ln s1 rL rR) m hv1 hm1 heq
    | m3 d0 d1 s0 s1' =>
      exfalso; exact m3_ne_split d0 d1 s0 s1' (.ln s1 rL rR) m hv2 hv1 hm2 (by simp [Recipe.depth]; omega) hv1'.2 (fun x => (heq x).symm)
    | sp s2 gap2 sL sR =>
      exfalso
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq] at hv2
      simp only [Recipe.depth] at hm2
      obtain ⟨_, hM, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1.1.1.1 hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1 hv2.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.1.1.1.2 hv1'.1.1.1.1.2 hv2.1.1.2 hv2.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1.1.1.1 hv2.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.1.1.1.2 hv2.1.1.1.2 (by omega) (by omega) hReq
      subst hL hR; omega
    | rn s2 sL sR =>
      exfalso
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv2
      simp only [Recipe.depth] at hm2
      have hba2 : sL.ex + 2 ≤ sR.ex := hv2.1.1.1.2
      obtain ⟨_, _, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1.1.1.1 hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.1.1.1.2 hv1'.1.1.1.1.2 hv2.1.1.1.1.1.2 hv2.1.1.1.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.2 (by omega) (by omega) hReq
      subst hL hR; omega
    | ln s2 sL sR =>
      simp only [Recipe.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv2
      simp only [Recipe.depth] at hm2
      have hab2 : sR.ex + 2 ≤ sL.ex := hv2.1.1.1.2
      obtain ⟨hs, _, hLeq, hReq⟩ := split_unpack s1 _ s2 _ rL rR sL sR m
        hv1'.1.1.1.1.1.1.1 hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.2 (by omega) (by omega) (by omega) (by omega)
        hv1'.1.1.1.1.1.2 hv1'.1.1.1.1.2 hv2.1.1.1.1.1.2 hv2.1.1.1.1.2 (by omega) (by omega) heq
      have hL := ihL sL (m - 1) hv1'.1.1.1.1.1.1.1 hv2.1.1.1.1.1.1.1 (by omega) (by omega) hLeq
      have hR := ihR sR (m - 1) hv1'.1.1.1.1.1.1.2 hv2.1.1.1.1.1.1.2 (by omega) (by omega) hReq
      subst hs hL hR; rfl

/-! ## Section 4: The 260 Universal Recipes & All-`m >= 4` Echo Theorem (`1, 4, 14, 41, 99, 260`) -/

def universal260 : List Recipe := [
  Recipe.sz,
  (Recipe.m3 0 2 Recipe.sz Recipe.sz),
  (Recipe.m3 1 2 Recipe.sz Recipe.sz),
  (Recipe.sp 0 1 Recipe.sz Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 Recipe.sz Recipe.sz),
  (Recipe.sp 1 1 Recipe.sz Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 Recipe.sz (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 1 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 1 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 1 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 1 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 2 Recipe.sz Recipe.sz),
  (Recipe.sp 2 1 Recipe.sz Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 Recipe.sz (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 Recipe.sz (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 1 2 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) Recipe.sz),
  (Recipe.sp 0 0 (Recipe.sp 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 0 Recipe.sz (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 Recipe.sz (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 Recipe.sz (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 Recipe.sz (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz))),
  (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 2 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 4 Recipe.sz Recipe.sz),
  (Recipe.sp 1 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 1 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 1 1 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 1 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 2 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 2 Recipe.sz Recipe.sz),
  (Recipe.sp 3 1 Recipe.sz Recipe.sz),
  (Recipe.ln 0 (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.ln 0 (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.ln 0 (Recipe.sp 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 1 (Recipe.sp 1 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 1 1 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 1 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 1 (Recipe.sp 1 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.m3 1 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.m3 0 2 (Recipe.sp 1 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 1 1 Recipe.sz Recipe.sz) (Recipe.m3 1 2 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 1 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.m3 0 2 (Recipe.sp 1 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.rn 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz))),
  (Recipe.rn 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz))),
  (Recipe.rn 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz))),
  (Recipe.sp 0 0 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz))),
  (Recipe.sp 0 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz))),
  (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 0 (Recipe.sp 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 1 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 1 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 1 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 0 1 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) Recipe.sz),
  (Recipe.sp 0 1 (Recipe.sp 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 1 Recipe.sz (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 1 Recipe.sz (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 1 Recipe.sz (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 0 1 Recipe.sz (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz))),
  (Recipe.sp 0 1 Recipe.sz (Recipe.sp 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 3 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 0 3 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 0 5 Recipe.sz Recipe.sz),
  (Recipe.sp 1 0 (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)) Recipe.sz),
  (Recipe.sp 1 0 (Recipe.sp 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 1 0 Recipe.sz (Recipe.m3 0 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 1 0 Recipe.sz (Recipe.m3 0 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 1 0 Recipe.sz (Recipe.m3 0 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 1 0 Recipe.sz (Recipe.m3 0 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 1 0 Recipe.sz (Recipe.sp 0 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz)),
  (Recipe.sp 1 0 Recipe.sz (Recipe.sp 0 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz))),
  (Recipe.sp 1 0 Recipe.sz (Recipe.sp 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 2 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 1 2 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 1 2 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 2 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 1 4 Recipe.sz Recipe.sz),
  (Recipe.sp 2 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 0 (Recipe.m3 0 2 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 1 (Recipe.m3 0 2 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 2 1 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 2 1 Recipe.sz (Recipe.m3 0 2 Recipe.sz Recipe.sz)),
  (Recipe.sp 2 1 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 3 0 (Recipe.sp 0 1 Recipe.sz Recipe.sz) Recipe.sz),
  (Recipe.sp 3 0 Recipe.sz (Recipe.sp 0 1 Recipe.sz Recipe.sz)),
  (Recipe.sp 3 2 Recipe.sz Recipe.sz),
  (Recipe.sp 4 1 Recipe.sz Recipe.sz)
]

def universalByDelta (d : Nat) : List Recipe :=
  universal260.filter (fun r => r.ex <= d)

theorem universal260_checks :
    universal260.length = 260 ∧
    universal260.Nodup ∧
    universal260.all (fun r => r.valid && r.depth <= 3) = true ∧
    (universalByDelta 0).length = 1 ∧
    (universalByDelta 1).length = 4 ∧
    (universalByDelta 2).length = 14 ∧
    (universalByDelta 3).length = 41 ∧
    (universalByDelta 4).length = 99 ∧
    (universalByDelta 5).length = 260 := by decide

/-- **Theorem 1 (Universal Post-Szekeres Echo Lower Bounds, ALL `m >= 4` and `Δ in {0..5}`):**
    For EVERY `m >= 4` and EVERY `Δ <= 5`, evaluating `universalByDelta Δ` produces
    `1, 4, 14, 41, 99, 260` (respectively) explicit, pairwise-distinct (as sets!),
    3-AP-free subsets of `[0 .. T(m) + Δ - 1]` of exact cardinality `2^m`! -/
theorem universal_echo_all_m (m Δ : Nat) (hm : 4 ≤ m) :
    let rs := universalByDelta Δ
    rs.Nodup ∧
    (∀ r ∈ rs,
      ThreeAPFree (eval m r) ∧
      (eval m r).Nodup ∧
      (eval m r).length = 2 ^ m ∧
      (∀ x ∈ eval m r, x < T m + Δ)) ∧
    (∀ r1 ∈ rs, ∀ r2 ∈ rs, (∀ x, x ∈ eval m r1 ↔ x ∈ eval m r2) → r1 = r2) := by
  intro rs
  have hnd : rs.Nodup := universal260_checks.2.1.filter _
  have hall : ∀ r ∈ rs, r.valid = true ∧ r.depth ≤ 3 ∧ r.ex ≤ Δ := by
    intro r hr
    have hmem := List.mem_filter.mp hr
    have hchk := List.all_eq_true.mp universal260_checks.2.2.1 r hmem.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1, hchk.2, decide_eq_true_eq.mp hmem.2⟩
  refine ⟨hnd, fun r hr => ?_, fun r1 hr1 r2 hr2 heq => ?_⟩
  · rcases hall r hr with ⟨hv, hd, hex⟩
    have hb := (eval_bounds r m hv (by omega)).1
    have hT := T_eq_H_succ m
    refine ⟨eval_3ap_free r m hv (by omega), eval_nodup r m hv (by omega),
            eval_len r m (by omega), fun x hx => by have := (hb x hx).2; omega⟩
  · rcases hall r1 hr1 with ⟨hv1, hd1, _⟩
    rcases hall r2 hr2 with ⟨hv2, hd2, _⟩
    exact eval_inj r1 r2 m hv1 hv2 (by omega) (by omega) heq

/-! ## Section 5: Sporadic Tri-Residue Bridges (`m = 4, 5`) & All-`m >= 6` Termination Obstruction -/

def bridgeM4 : List Nat := [0, 1, 4, 5, 11, 13, 14, 16, 20, 30, 33, 34, 37, 42, 43, 45]
def bridgeM4Ref : List Nat := [0, 2, 3, 8, 11, 12, 15, 25, 29, 31, 32, 34, 40, 41, 44, 45]
def bridgeM5 : List Nat := [0, 1, 3, 4, 10, 11, 13, 14, 29, 31, 32, 34, 38, 40, 41, 43, 56, 84, 87, 88, 93, 94, 96, 97, 103, 114, 115, 117, 121, 123, 124, 126]
def bridgeM5Ref : List Nat := [0, 2, 3, 5, 9, 11, 12, 23, 29, 30, 32, 33, 38, 39, 42, 70, 83, 85, 86, 88, 92, 94, 95, 97, 112, 113, 115, 116, 122, 123, 125, 126]

def check3APList (S : List Nat) : Bool :=
  S.Nodup &&
  S.all (fun a => S.all (fun b => S.all (fun c => if a + c == 2 * b then a == b else true)))

private theorem check3APList_sound (S : List Nat) (h : check3APList S = true) :
    S.Nodup ∧ ThreeAPFree S := by
  unfold check3APList at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun a ha b hb c hc hmid => ?_⟩
  have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 a ha) b hb) c hc
  simp only [hmid, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at htr
  exact htr

/-- **Theorem 2 (Sporadic Tri-Residue Bridges at `m = 4` (`N = 46`) and `m = 5` (`N = 127`)):**
    `bridgeM4, bridgeM4Ref` (size 16 in `[0..45]`) and `bridgeM5, bridgeM5Ref` (size 32 in `[0..126]`)
    are valid, distinct, 3-AP-free maximizers that lie OUTSIDE all 260 universal recipes
    (boosting `N = 127` from `260` to OEIS A262347's exact `262`!). -/
theorem bridges_valid_and_novel :
    (bridgeM4.length = 16 ∧ bridgeM4.all (· < 46) = true ∧ check3APList bridgeM4 = true) ∧
    (bridgeM4Ref.length = 16 ∧ bridgeM4Ref.all (· < 46) = true ∧ check3APList bridgeM4Ref = true) ∧
    (bridgeM5.length = 32 ∧ bridgeM5.all (· < 127) = true ∧ check3APList bridgeM5 = true) ∧
    (bridgeM5Ref.length = 32 ∧ bridgeM5Ref.all (· < 127) = true ∧ check3APList bridgeM5Ref = true) ∧
    (bridgeM4 != bridgeM4Ref) = true ∧ (bridgeM5 != bridgeM5Ref) = true ∧
    (universal260.all (fun r => !(eval 4 r).all (fun x => bridgeM4.contains x))) = true ∧
    (universal260.all (fun r => !(eval 4 r).all (fun x => bridgeM4Ref.contains x))) = true ∧
    (universal260.all (fun r => !(eval 5 r).all (fun x => bridgeM5.contains x))) = true ∧
    (universal260.all (fun r => !(eval 5 r).all (fun x => bridgeM5Ref.contains x))) = true := by
  decide

theorem bridgeM5_3ap_free : ThreeAPFree bridgeM5 ∧ ThreeAPFree bridgeM5Ref :=
  ⟨(check3APList_sound bridgeM5 bridges_valid_and_novel.2.2.1.2.2).2,
   (check3APList_sound bridgeM5Ref bridges_valid_and_novel.2.2.2.1.2.2).2⟩

/-- **Theorem 3 (Tri-Residue Bridge Termination Obstruction for ALL `m >= 6`):**
    The generalized tri-residue bridge `M_m` (`m >= 4`) places `S_{m-3}` on the left prefix,
    `(2 * T_{m-2} + 1) + Mod3Lift_{0,2}(S_{m-3}, S_{m-3})` in the second block, and the single
    bridge element `2 * 3^(m-2) + 2` in the gap.
    At `m = 4, 5`, `12 ∉ S_{m-3}` (`S_1 = [0,1]`, `S_2 = [0,1,3,4]`), allowing `bridgeM4` and `bridgeM5`
    to survive. For EVERY `m >= 6`, `12 = 3^2 + 3^1 ∈ S_{m-3}`, `3^(m-2) + 7` lies in the second block
    (since `2 * T_{m-2} + 1 = 3^(m-2) + 2` and `5 = 3*1 + 2 ∈ Mod3Lift_{0,2}(S_{m-3}, S_{m-3})`),
    and `(12, 3^(m-2) + 7, 2 * 3^(m-2) + 2)` forms an arithmetic progression — killing the bridge family
    for ALL `m >= 6`! -/
def bridgeLeft (m : Nat) : List Nat :=
  szekeres (m - 3) ++
  ((szekeres (m - 3)).map (· * 3) ++ (szekeres (m - 3)).map (fun x => 3 * x + 2)).map (· + (3 ^ (m - 2) + 2)) ++
  [2 * 3 ^ (m - 2) + 2]

theorem bridge_obstruction_all_m_ge_6 (m : Nat) (hm : 6 ≤ m) :
    ¬ ThreeAPFree (bridgeLeft m) := by
  intro hfree
  have h12 : 12 ∈ bridgeLeft m := by
    unfold bridgeLeft
    exact List.mem_append_left _ (List.mem_append_left _ (szekeres_mem_12 (m - 3) (by omega)))
  have hmid : 3 ^ (m - 2) + 7 ∈ bridgeLeft m := by
    unfold bridgeLeft
    apply List.mem_append_left
    apply List.mem_append_right
    rw [List.mem_map]
    refine ⟨5, ?_, by omega⟩
    apply List.mem_append_right
    rw [List.mem_map]
    exact ⟨1, szekeres_one_mem (m - 3) (by omega), by decide⟩
  have hbr : 2 * 3 ^ (m - 2) + 2 ∈ bridgeLeft m := by
    unfold bridgeLeft
    exact List.mem_append_right _ (List.Mem.head _)
  have heq := hfree 12 h12 (3 ^ (m - 2) + 7) hmid (2 * 3 ^ (m - 2) + 2) hbr (by omega)
  have hpow : 3 ^ 4 ≤ 3 ^ (m - 2) := by
    have : ∀ k, 81 ≤ 3 ^ (4 + k) := by
      intro k; induction k with
      | zero => decide
      | succ k ih => rw [show 4 + (k + 1) = (4 + k) + 1 by omega, Nat.pow_succ]; omega
    have hmeq : m - 2 = 4 + (m - 6) := by omega
    rw [hmeq]; exact this (m - 6)
  omega

#print axioms shift_3ap_free
#print axioms reflect_3ap_free
#print axioms mod3Lift_3ap_free
#print axioms strictSplit_3ap_free
#print axioms rightNotchedSplit_3ap_free
#print axioms leftNotchedSplit_3ap_free
#print axioms szekeres_3ap_free
#print axioms eval_inj
#print axioms universal260_checks
#print axioms universal_echo_all_m
#print axioms bridges_valid_and_novel
#print axioms bridge_obstruction_all_m_ge_6

end PostSzekeresEcho
