#!/usr/bin/env python3
"""Generate standalone zero-Mathlib lean/Lasserre3CyclicSOS.lean."""
import json
import sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).parent))
from l3_agl_solver import build_basis_and_orbits, has_3ap_mod, canon_agl
from certify_l3_separation import solve_pure_vs_pos, build_interior_strict_psd_y

OUT = ROOT / "lean" / "Lasserre3CyclicSOS.lean"
CERTS_PATH = Path(__file__).parent / "l3_exact_certs.json"


def mask_of(seq):
    m = 0
    for x in seq:
        m |= (1 << x)
    return m


def find_3ap_witness(U, p, inv2):
    s = set(U)
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            a, c = U[i], U[j]
            b = ((a + c) * inv2) % p
            if b in s and b != a and b != c:
                return (a, b, c)
    return None


def find_agl_witness(U, target_mask, p):
    for a in range(1, p):
        for b in range(p):
            img = 0
            for x in U:
                img |= (1 << ((a * x + b) % p))
            if img == target_mask:
                return (a, b)
    raise RuntimeError(f"No AGL witness for U={U} -> mask={target_mask} mod {p}")


def build_dual_lean_data(p, cert_entry):
    data = build_basis_and_orbits(p, level=3)
    inv_tab = [0] + [pow(a, -1, p) for a in range(1, p)]
    inv2 = inv_tab[2]
    reps = data["reps"]
    m = len(reps)
    id_to_orbit = data["id_to_orbit"]
    n_orbs = len(id_to_orbit)
    o2id = {o: idx for idx, o in enumerate(id_to_orbit)}
    orb_masks = [mask_of(o) for o in id_to_orbit]
    rep_masks = [mask_of(r) for r in reps]

    rep_wits = []
    for r in reps:
        oid = o2id[canon_agl(r, p, inv_tab)]
        a, b = find_agl_witness(r, orb_masks[oid], p)
        rep_wits.append((a, b, oid))

    pair_rows = []
    for i in range(m):
        ri = set(reps[i])
        j_list = []
        for j in range(i, m):
            rj = reps[j]
            t_list = []
            for t in range(p):
                U = tuple(sorted(ri.union((x + t) % p for x in rj)))
                w3 = find_3ap_witness(U, p, inv2)
                if w3 is not None:
                    t_list.append(f".ap3 {w3[0]} {w3[1]} {w3[2]}")
                else:
                    oid = o2id[canon_agl(U, p, inv_tab)]
                    a, b = find_agl_witness(U, orb_masks[oid], p)
                    t_list.append(f".orb {a} {b} {oid}")
            j_list.append("[" + ", ".join(t_list) + "]")
        pair_rows.append("[" + ", ".join(j_list) + "]")

    term_strs = []
    for t in cert_entry["terms"]:
        w = int(t["w"])
        if t["kind"] == "B0":
            v0 = int(t["v"][0])
            u = [int(x) for x in t["v"][1:]]
            term_strs.append(f".b0 {w} ({v0}) [" + ", ".join(f"({x})" for x in u) + "]")
        else:
            a = [int(x) for x in t["a"]]
            b = [int(x) for x in t["b"]]
            term_strs.append(
                f".b1 {w} [" + ", ".join(f"({x})" for x in a) + "] ["
                + ", ".join(f"({x})" for x in b) + "]"
            )

    return {
        "p": p,
        "inv_tab": inv_tab,
        "reps": rep_masks,
        "orb_masks": orb_masks,
        "rep_wits": rep_wits,
        "pair_rows": pair_rows,
        "cos_int": [int(x) for x in cert_entry["cos_int"]],
        "sin_int": [int(x) for x in cert_entry["sin_int"]],
        "terms": term_strs,
        "m": m,
        "n_orbs": n_orbs,
    }


def build_z13_l2_primal_data():
    p = 13
    data, y2, _, _, _ = solve_pure_vs_pos(13, level=2, nonneg_all=True, tol=1e-8)
    y_int, _, _ = build_interior_strict_psd_y(13, level=2)
    inv_tab = [0] + [pow(a, -1, p) for a in range(1, p)]
    inv2 = inv_tab[2]
    o2id = {o: i for i, o in enumerate(data["id_to_orbit"])}

    y_mix = 0.92 * y2 + 0.08 * y_int
    D = 10000
    y_num = [D] + [int(round(v * D)) for v in y_mix[1:]]
    obj_num = 13 * y_num[1]
    assert obj_num == 40859, f"Expected 40859, got {obj_num}"

    basis_sets = [()] + [(i,) for i in range(p)] + [(i, j) for i in range(p) for j in range(i + 1, p)]
    basis_masks = [mask_of(b) for b in basis_sets]
    n = len(basis_sets)
    assert n == 92

    kv_map = {}
    for i in range(n):
        si = set(basis_sets[i])
        for j in range(i, n):
            U = tuple(sorted(si.union(basis_sets[j])))
            if not has_3ap_mod(U, p, inv2):
                m_u = mask_of(U)
                val = y_num[o2id[canon_agl(U, p, inv_tab)]]
                if val != 0:
                    kv_map[m_u] = val

    M = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for j in range(i, n):
            u = basis_masks[i] | basis_masks[j]
            M[i, j] = M[j, i] = kv_map.get(u, 0)

    w = np.array([1] + [2] * 13 + [4] * 78, dtype=np.int64)
    Mw = w[:, None] * M * w[None, :]
    eigs = np.linalg.eigvalsh(Mw.astype(np.float64))
    assert eigs[0] > 5.0
    eps = 0.7 * eigs[0]
    L = np.linalg.cholesky(Mw.astype(np.float64) - eps * np.eye(n))
    S = 1000
    Q = np.rint(S * L.T).astype(np.int64)
    R = (S * S) * Mw - Q.T @ Q
    diag = np.diag(R)
    off = np.sum(np.abs(R), axis=1) - np.abs(diag)
    margin = int(np.min(diag - off))
    assert margin > 0, f"Margin failed: {margin}"

    q_cols = [[int(Q[k, j]) for k in range(j + 1)] for j in range(n)]
    for i in range(n):
        for j in range(i, n):
            dot = sum(q_cols[i][k] * q_cols[j][k] for k in range(i + 1))
            assert dot == int((Q.T @ Q)[i, j])

    items = sorted(kv_map.items())

    def build_tree_str(arr):
        if not arr:
            return ".leaf"
        mid = len(arr) // 2
        k, v = arr[mid]
        l = build_tree_str(arr[:mid])
        r = build_tree_str(arr[mid + 1:])
        return f"(.node {k} ({v}) {l} {r})"

    return {
        "D": D,
        "obj_num": obj_num,
        "S": S,
        "w": [int(x) for x in w],
        "basis_masks": basis_masks,
        "q_cols": q_cols,
        "tree_str": build_tree_str(items),
        "n_kv": len(items),
        "margin": margin,
    }


LEAN_SECTIONS_1_2 = r'''/-!
# AGL(1, F_p)-Invariant Lasserre Level-3 (Degree-6 SOS) & Strict L_3 < L_2 Separation on Z_p

Standalone zero-Mathlib Lean 4.35.0 formalization (zero `sorry`, zero `native_decide`,
zero `Classical.choice`, strictly `[propext, Quot.sound]`):

1. Literal non-symmetric Lasserre-`r` relaxation `CyclicLasserrePos p r D μ` on `Z_p`
   (NO symmetry assumed on `μ`), with `indicator_feasible` and unconditional `AGL(1, F_p)`
   symmetrization (`aglAvg_feasible`).
2. Exact zero-float integer degree-6 SOS dual certificates (`B0` + `B1` integer waves):
   - `l3_upper_Z11`: `L_3^+(Z_11) ≤ 40006/10000` (4 squares, certifies `α_3(Z_11) ≤ 4`).
   - `l3_upper_Z13`: `L_3^+(Z_13) ≤ 40001/10000` (6 squares, certifies `α_3(Z_13) ≤ 4`).
3. Exact zero-float full `92 × 92` moment-matrix primal PSD witness on `Z_13`
   via pure integer Cholesky + Gershgorin diagonal dominance (`1000^2 * W M W = Q^T Q + R`):
   - `l2_lower_Z13`: `L_2^+(Z_13) ≥ 40859/10000`.
4. **HEADLINE THEOREM A.1 (`strict_L3_lt_L2_separation_Z13`):**
   `α_3(Z_13) = 4 ≤ L_3^+(Z_13) ≤ 40001/10000 < 40859/10000 ≤ L_2^+(Z_13)`.
5. Negative tamper controls.
-/

set_option autoImplicit false

namespace Lasserre3CyclicSOS

/-! ## 1. Finite Integer Sums & Bitmask Primitives -/

def sumList {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl
theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (L1 L2 : List α) (f : α → Int) :
    sumList (L1 ++ L2) f = sumList L1 f + sumList L2 f := by
  induction L1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

theorem sumList_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Int) :
    sumList (L.flatMap g) f = sumList L (fun x => sumList (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumList_zero {α : Type} (L : List α) : sumList L (fun _ => 0) = 0 := by
  rw [sumList_const, Int.mul_zero]

theorem sumList_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumList L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_le {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x ≤ g x) : sumList L f ≤ sumList L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumList A (fun a => sumList B (fun b => f a b)) =
      sumList B (fun b => sumList A (fun a => f a b)) := by
  induction A with
  | nil => simp [sumList, sumList_zero]
  | cons a as ih =>
    simp only [sumList, ih]
    rw [← sumList_add]

theorem sumList_eq_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, f x = 0) : sumList L f = 0 := by
  rw [sumList_congr h, sumList_zero]

theorem list_getD_eq_getElem {α : Type} (L : List α) (i : Nat) (d : α) (h : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, h]

theorem list_getD_eq_default {α : Type} (L : List α) (i : Nat) (d : α) (h : L.length ≤ i) :
    L.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg _

private theorem getD_mem {α : Type} (L : List α) (i : Nat) (d : α) (h : i < L.length) :
    L.getD i d ∈ L := by
  rw [list_getD_eq_getElem _ _ _ h]
  exact List.getElem_mem h

private theorem sumList_erase_nat (x : Nat) (f : Nat → Int) :
    ∀ (L : List Nat), x ∈ L → sumList L f = f x + sumList (L.erase x) f
  | [], h => nomatch h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase_cons_head, sumList]
    · have hne : (y == x) = false := beq_false_of_ne hxy
      have hmem : x ∈ ys := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hxy
        · exact h'
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
      rw [sumList_erase_nat x f ys hmem]
      omega

private theorem mem_erase_nat_iff {x y : Nat} {L : List Nat} (hnod : L.Nodup) :
    y ∈ L.erase x ↔ y ∈ L ∧ y ≠ x := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at hnod
    by_cases hzx : z = x
    · subst hzx
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hy
        refine ⟨Or.inr hy, fun h => hnod.1 (h ▸ hy)⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact absurd rfl hne
        · exact hy
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hnod.2]
      constructor
      · rintro (rfl | ⟨hy, hyn⟩)
        · exact ⟨Or.inl rfl, hzx⟩
        · exact ⟨Or.inr hy, hyn⟩
      · rintro ⟨rfl | hy, hyn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hyn⟩

theorem sumList_eq_of_nodup_iff {f : Nat → Int} :
    ∀ {L1 L2 : List Nat}, L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      sumList L1 f = sumList L2 f
  | [], L2, _, _, hiff => by
    cases L2 with
    | nil => rfl
    | cons y _ =>
      have := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | x :: xs, L2, h1, h2, hiff => by
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ L2 := (hiff x).mp (List.mem_cons_self ..)
    rw [sumList_cons, sumList_erase_nat x f L2 hx2]
    have hnodE : (L2.erase x).Nodup := h2.erase x
    have hiffE : ∀ y, y ∈ xs ↔ y ∈ L2.erase x := by
      intro y
      rw [mem_erase_nat_iff h2, ← hiff y, List.mem_cons]
      constructor
      · intro hy; exact ⟨Or.inr hy, fun heq => h1.1 (heq ▸ hy)⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact absurd rfl hne
        · exact hy
    rw [sumList_eq_of_nodup_iff h1.2 hnodE hiffE]

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

theorem sumList_range_bij (n : Nat) (f g : Nat → Nat) (h : Nat → Int)
    (hf : ∀ x < n, f x < n ∧ g (f x) = x)
    (hg : ∀ y < n, g y < n ∧ f (g y) = y) :
    sumList (List.range n) (fun x => h (f x)) = sumList (List.range n) h := by
  rw [← sumList_map]
  have hnodM : ((List.range n).map f).Nodup := by
    have hnodR := nodup_range n
    have hinj : ∀ a ∈ List.range n, ∀ b ∈ List.range n, f a = f b → a = b := by
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have := congrArg g hab
      rwa [(hf a ha).2, (hf b hb).2] at this
    have hgen : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hn hi
        rw [List.nodup_cons] at hn
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hn.2 (fun a ha b hb => hi a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨y, hy, heq⟩ := hm
        have := hi y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) heq
        subst this; exact hn.1 hy
    exact hgen (List.range n) hnodR hinj
  apply sumList_eq_of_nodup_iff hnodM (nodup_range n)
  intro y
  rw [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hf x (List.mem_range.mp hx)).1
  · intro hy
    exact ⟨g y, List.mem_range.mpr (hg y hy).1, (hg y hy).2⟩

theorem filter_length_range_bij (n : Nat) (f g : Nat → Nat) (p q : Nat → Bool)
    (hf : ∀ x < n, f x < n ∧ g (f x) = x)
    (hg : ∀ y < n, g y < n ∧ f (g y) = y)
    (hpq : ∀ x < n, q (f x) = p x) :
    ((List.range n).filter p).length = ((List.range n).filter q).length := by
  have hsum : ∀ (L : List Nat) (r : Nat → Bool),
      ((L.filter r).length : Int) = sumList L (fun x => if r x then 1 else 0) := by
    intro L r
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, sumList]
      cases r x <;> simp [ih] <;> omega
  have h1 := hsum (List.range n) p
  have h2 := hsum (List.range n) q
  have h3 : sumList (List.range n) (fun x => if p x then (1 : Int) else 0) =
      sumList (List.range n) (fun x => if q (f x) then (1 : Int) else 0) := by
    apply sumList_congr
    intro x hx
    rw [hpq x (List.mem_range.mp hx)]
  have h4 := sumList_range_bij n f g (fun y => if q y then (1 : Int) else 0) hf hg
  omega

/-! ## 2. Bitmask Subsets of `Z_p`, Literal `CyclicLasserrePos`, and Indicator Feasibility -/

def isSubP (p S : Nat) : Prop := ∀ i, S.testBit i = true → i < p
def popcountP (p S : Nat) : Nat := ((List.range p).filter (fun i => S.testBit i)).length

def has3APMod (p S : Nat) : Prop :=
  ∃ a b c : Nat, a < p ∧ b < p ∧ c < p ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (a + c) % p = (2 * b) % p ∧
    S.testBit a = true ∧ S.testBit b = true ∧ S.testBit c = true

def is3APFreeMod (p S : Nat) : Prop := ¬ has3APMod p S

structure CyclicLasserrePos (p r : Nat) (D : Int) (μ : Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ 0 = D
  ap3_zero : ∀ S, has3APMod p S → μ S = 0
  bounds : ∀ S, isSubP p S → popcountP p S ≤ 2 * r → 0 ≤ μ S ∧ μ S ≤ D
  sos : ∀ poly : List (Int × Nat),
    (∀ ct ∈ poly, isSubP p ct.2 ∧ popcountP p ct.2 ≤ r) →
    0 ≤ sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2)))

def indicator (A S : Nat) : Int := if (S &&& A) == S then 1 else 0

private theorem sub_union_iff (T1 T2 A : Nat) :
    ((T1 ||| T2) &&& A == (T1 ||| T2)) = ((T1 &&& A == T1) && (T2 &&& A == T2)) := by
  cases h : ((T1 ||| T2) &&& A == (T1 ||| T2)) with
  | true =>
    have heq := beq_iff_eq.mp h
    have h1 : (T1 &&& A) = T1 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) heq
      rw [Nat.testBit_and, Nat.testBit_or] at hi
      rw [Nat.testBit_and]
      cases hT1 : T1.testBit i <;> simp [hT1] at hi ⊢
      exact hi
    have h2 : (T2 &&& A) = T2 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) heq
      rw [Nat.testBit_and, Nat.testBit_or] at hi
      rw [Nat.testBit_and]
      cases hT2 : T2.testBit i <;> simp [hT2] at hi ⊢
      exact hi
    rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]; rfl
  | false =>
    cases h1 : (T1 &&& A == T1) with
    | false => rfl
    | true =>
      cases h2 : (T2 &&& A == T2) with
      | false => rfl
      | true =>
        exfalso
        have e1 := beq_iff_eq.mp h1
        have e2 := beq_iff_eq.mp h2
        have e12 : ((T1 ||| T2) &&& A) = (T1 ||| T2) := by
          apply Nat.eq_of_testBit_eq; intro i
          have i1 := congrArg (fun x => x.testBit i) e1
          have i2 := congrArg (fun x => x.testBit i) e2
          rw [Nat.testBit_and] at i1 i2
          rw [Nat.testBit_and, Nat.testBit_or]
          cases hT1 : T1.testBit i <;> cases hT2 : T2.testBit i <;> simp [hT1, hT2] at i1 i2 ⊢
          · exact i2
          · exact i1
          · exact i1
        rw [beq_iff_eq.mpr e12] at h; exact Bool.noConfusion h

theorem indicator_feasible (p r A : Nat) (hfree : is3APFreeMod p A) :
    CyclicLasserrePos p r 1 (indicator A) where
  D_pos := by omega
  norm := by simp [indicator]
  ap3_zero := by
    intro S ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hap, hSa, hSb, hSc⟩
    unfold indicator
    cases h : (S &&& A == S) with
    | false => rfl
    | true =>
      exfalso
      have heq := beq_iff_eq.mp h
      have hbit : ∀ i, S.testBit i = true → A.testBit i = true := by
        intro i hi
        have h0 := congrArg (fun x => x.testBit i) heq
        rw [Nat.testBit_and, hi, Bool.true_and] at h0
        exact h0
      exact hfree ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hap, hbit a hSa, hbit b hSb, hbit c hSc⟩
  bounds := by
    intro S _ _
    unfold indicator; split <;> omega
  sos := by
    intro poly _
    have hfac : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * indicator A (ct1.2 ||| ct2.2))) =
        (sumList poly (fun ct => ct.1 * indicator A ct.2)) * (sumList poly (fun ct => ct.1 * indicator A ct.2)) := by
      have h1 : ∀ ct1 : Int × Nat,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * indicator A (ct1.2 ||| ct2.2)) =
            (ct1.1 * indicator A ct1.2) * sumList poly (fun ct2 => ct2.1 * indicator A ct2.2) := by
        intro ct1
        rw [← sumList_mul_left]
        apply sumList_congr
        intro ct2 _
        simp only [indicator, sub_union_iff]
        cases (ct1.2 &&& A == ct1.2) <;> cases (ct2.2 &&& A == ct2.2) <;> simp
      rw [sumList_congr (fun ct1 _ => h1 ct1), sumList_mul_right]
    rw [hfac]
    exact int_mul_self_nonneg _

theorem indicator_obj (p A : Nat) :
    sumList (List.range p) (fun x => indicator A (1 <<< x)) = (popcountP p A : Int) := by
  unfold popcountP
  have h : ∀ L : List Nat, sumList L (fun x => indicator A (1 <<< x)) = ((L.filter (fun x => A.testBit x)).length : Int) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [sumList, List.filter_cons]
      have hbit : (((1 <<< x) &&& A) == (1 <<< x)) = A.testBit x := by
        cases hAx : A.testBit x with
        | true =>
          apply beq_iff_eq.mpr
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
          by_cases hxi : x = i
          · subst hxi; simp [hAx]
          · simp [decide_eq_false hxi]
        | false =>
          cases hq : (((1 <<< x) &&& A) == (1 <<< x)) with
          | false => rfl
          | true =>
            exfalso
            have heq := congrArg (fun z => z.testBit x) (beq_iff_eq.mp hq)
            rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, hAx] at heq
            simp at heq
      rw [ih]
      have hind : indicator A (1 <<< x) = if A.testBit x then 1 else 0 := by
        unfold indicator; rw [hbit]
      rw [hind]
      cases A.testBit x <;> simp <;> omega
  exact h (List.range p)
'''


LEAN_SECTION_3 = r'''
/-! ## 3. Unconditional `AGL(1, F_p)` Symmetrization (Removes Any Symmetry Assumption!) -/

def setBitsFrom (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (if pred k then 1 <<< k else 0) ||| setBitsFrom pred k

theorem testBit_setBitsFrom (pred : Nat → Bool) :
    ∀ (n i : Nat), (setBitsFrom pred n).testBit i = if i < n then pred i else false
  | 0, i => by simp [setBitsFrom]
  | k + 1, i => by
    rw [setBitsFrom, Nat.testBit_or, testBit_setBitsFrom pred k i]
    by_cases hik : i = k
    · subst hik
      have hlt1 : ¬ (i < i) := Nat.lt_irrefl i
      have hlt2 : i < i + 1 := Nat.lt_succ_self i
      simp only [hlt1, hlt2, ↓reduceIte, Bool.or_false]
      cases pred i <;> simp [Nat.one_shiftLeft]
    · have hne : decide (k = i) = false := decide_eq_false (Ne.symm hik)
      have hbit0 : (if pred k then 1 <<< k else 0).testBit i = false := by
        cases pred k <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, hne]
      rw [hbit0, Bool.false_or]
      by_cases hlt : i < k
      · have hlt2 : i < k + 1 := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ (i < k + 1) := by omega
        simp [hlt, hlt2]

def affMap (p aInv b S : Nat) : Nat :=
  setBitsFrom (fun y => S.testBit ((aInv * ((y + p - b % p) % p)) % p)) p

def shiftMask (p t S : Nat) : Nat := affMap p 1 t S

def checkPrimeInv (p : Nat) (invTab : List Nat) : Bool :=
  decide (3 ≤ p) &&
  decide (invTab.length == p) &&
  (List.range (p - 1)).all (fun a0 =>
    let a := a0 + 1
    let ai := invTab.getD a 0
    decide (1 ≤ ai) && decide (ai < p) && decide ((a * ai) % p == 1))

structure PrimeInvSpec (p : Nat) (invTab : List Nat) : Prop where
  p_ge : 3 ≤ p
  inv_ok : ∀ a, 1 ≤ a → a < p →
    1 ≤ invTab.getD a 0 ∧ invTab.getD a 0 < p ∧ (a * invTab.getD a 0) % p = 1

theorem checkPrimeInv_sound (p : Nat) (invTab : List Nat) (h : checkPrimeInv p invTab = true) :
    PrimeInvSpec p invTab := by
  unfold checkPrimeInv at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_⟩
  intro a ha1 hap
  have hmem : a - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
  have hall := h.2 (a - 1) hmem
  have heq : a - 1 + 1 = a := by omega
  simp only [heq, beq_iff_eq] at hall
  exact ⟨hall.1.1, hall.1.2, hall.2⟩

private theorem mod_aff_left_inv {p a aInv b x : Nat}
    (hp : 0 < p) (hinv : (a * aInv) % p = 1) (hx : x < p) :
    (aInv * (((a * x + b) % p + p - b % p) % p)) % p = x := by
  have hsub : ((a * x + b) % p + p - b % p) % p = (a * x) % p := by
    have h1 : (a * x + b) % p = ((a * x) % p + b % p) % p := Nat.add_mod _ _ _
    have hax : (a * x) % p < p := Nat.mod_lt _ hp
    have hb : b % p < p := Nat.mod_lt _ hp
    rw [h1]
    by_cases hlt : (a * x) % p + b % p < p
    · rw [Nat.mod_eq_of_lt hlt]
      have : (a * x) % p + b % p + p - b % p = (a * x) % p + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hax]
    · have hmod : ((a * x) % p + b % p) % p = (a * x) % p + b % p - p := by
        have hlt2 : (a * x) % p + b % p - p < p := by omega
        have heq : (a * x) % p + b % p = ((a * x) % p + b % p - p) + p := by omega
        calc ((a * x) % p + b % p) % p
            = (((a * x) % p + b % p - p) + p) % p := congrArg (· % p) heq
          _ = ((a * x) % p + b % p - p) % p := Nat.add_mod_right _ _
          _ = (a * x) % p + b % p - p := Nat.mod_eq_of_lt hlt2
      rw [hmod]
      have : (a * x) % p + b % p - p + p - b % p = (a * x) % p := by omega
      rw [this, Nat.mod_eq_of_lt hax]
  rw [hsub]
  calc (aInv * ((a * x) % p)) % p
      = (aInv * (a * x)) % p := Nat.mul_mod_mod _ _ _
    _ = ((a * aInv) * x) % p := by rw [← Nat.mul_assoc, Nat.mul_comm aInv a]
    _ = (((a * aInv) % p) * x) % p := (Nat.mod_mul_mod _ _ _).symm
    _ = (1 * x) % p := by rw [hinv]
    _ = x := by rw [Nat.one_mul, Nat.mod_eq_of_lt hx]

private theorem mod_aff_right_inv {p a aInv b y : Nat}
    (hp : 0 < p) (hinv : (a * aInv) % p = 1) (hy : y < p) :
    (a * ((aInv * ((y + p - b % p) % p)) % p) + b) % p = y := by
  have h1 : (a * ((aInv * ((y + p - b % p) % p)) % p)) % p = (y + p - b % p) % p := by
    calc (a * ((aInv * ((y + p - b % p) % p)) % p)) % p
        = (a * (aInv * ((y + p - b % p) % p))) % p := Nat.mul_mod_mod _ _ _
      _ = ((a * aInv) * ((y + p - b % p) % p)) % p := by rw [Nat.mul_assoc]
      _ = (((a * aInv) % p) * ((y + p - b % p) % p)) % p := (Nat.mod_mul_mod _ _ _).symm
      _ = (y + p - b % p) % p := by rw [hinv, Nat.one_mul, Nat.mod_mod]
  rw [Nat.add_mod, h1]
  have hb : b % p < p := Nat.mod_lt _ hp
  by_cases hle : b % p ≤ y
  · have hm : (y + p - b % p) % p = y - b % p := by
      have : y + p - b % p = (y - b % p) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : y - b % p + b % p = y := by omega
    rw [this, Nat.mod_eq_of_lt hy]
  · have hm : (y + p - b % p) % p = y + p - b % p := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have : y + p - b % p + b % p = y + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem isSubP_affMap (p aInv b S : Nat) : isSubP p (affMap p aInv b S) := by
  intro i hi
  rw [affMap, testBit_setBitsFrom] at hi
  by_cases hlt : i < p
  · exact hlt
  · simp [hlt] at hi

theorem affMap_zero (p aInv b : Nat) : affMap p aInv b 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [affMap, testBit_setBitsFrom, Nat.zero_testBit]
  split <;> simp

theorem affMap_or (p aInv b S1 S2 : Nat) :
    affMap p aInv b (S1 ||| S2) = affMap p aInv b S1 ||| affMap p aInv b S2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, affMap, affMap, affMap, testBit_setBitsFrom, testBit_setBitsFrom, testBit_setBitsFrom]
  by_cases hlt : i < p
  · simp [hlt, Nat.testBit_or]
  · simp [hlt]

theorem popcountP_affMap {p a aInv b : Nat} (hp : 0 < p) (hinv : (a * aInv) % p = 1) (S : Nat) :
    popcountP p (affMap p aInv b S) = popcountP p S := by
  unfold popcountP
  symm
  apply filter_length_range_bij p (fun x => (a * x + b) % p) (fun y => (aInv * ((y + p - b % p) % p)) % p)
  · intro x hx; exact ⟨Nat.mod_lt _ hp, mod_aff_left_inv hp hinv hx⟩
  · intro y hy; exact ⟨Nat.mod_lt _ hp, mod_aff_right_inv hp hinv hy⟩
  · intro x hx
    rw [affMap, testBit_setBitsFrom]
    simp only [Nat.mod_lt _ hp, ↓reduceIte, mod_aff_left_inv hp hinv hx]

theorem has3APMod_affMap {p a aInv b S : Nat} (hp : 0 < p) (hinv : (a * aInv) % p = 1)
    (h : has3APMod p S) : has3APMod p (affMap p aInv b S) := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hap, hSx, hSy, hSz⟩ := h
  let x' := (a * x + b) % p
  let y' := (a * y + b) % p
  let z' := (a * z + b) % p
  have hinj : ∀ u v, u < p → v < p → (a * u + b) % p = (a * v + b) % p → u = v := by
    intro u v hu hv heq
    have := congrArg (fun w => (aInv * ((w + p - b % p) % p)) % p) heq
    rwa [mod_aff_left_inv hp hinv hu, mod_aff_left_inv hp hinv hv] at this
  have hbit : ∀ u, u < p → S.testBit u = true → (affMap p aInv b S).testBit ((a * u + b) % p) = true := by
    intro u hu hSu
    rw [affMap, testBit_setBitsFrom]
    simp only [Nat.mod_lt _ hp, ↓reduceIte, mod_aff_left_inv hp hinv hu, hSu]
  refine ⟨x', y', z', Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp,
    fun h => hxy (hinj x y hx hy h), fun h => hxz (hinj x z hx hz h), fun h => hyz (hinj y z hy hz h),
    ?_, hbit x hx hSx, hbit y hy hSy, hbit z hz hSz⟩
  calc (x' + z') % p
      = ((a * x + b) + (a * z + b)) % p := by rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (a * (x + z) + 2 * b) % p := by congr 1; rw [Nat.mul_add]; omega
    _ = ((a * ((x + z) % p)) % p + (2 * b) % p) % p := by rw [Nat.add_mod, Nat.mul_mod_mod]
    _ = ((a * ((2 * y) % p)) % p + (2 * b) % p) % p := by rw [hap]
    _ = (a * (2 * y) + 2 * b) % p := by rw [Nat.mul_mod_mod, ← Nat.add_mod]
    _ = (2 * (a * y + b)) % p := by congr 1; rw [Nat.mul_add, Nat.mul_left_comm a 2 y]
    _ = (2 * y') % p := (Nat.mul_mod_mod 2 (a * y + b) p).symm

theorem affMap_comp {p a1 a1Inv b1 a2 a2Inv b2 : Nat} (hp : 0 < p)
    (h1 : (a1 * a1Inv) % p = 1) (h2 : (a2 * a2Inv) % p = 1) (S : Nat) :
    affMap p a1Inv b1 (affMap p a2Inv b2 S) =
      affMap p ((a2Inv * a1Inv) % p) ((a1 * b2 + b1) % p) S := by
  apply Nat.eq_of_testBit_eq; intro y
  simp only [affMap, testBit_setBitsFrom]
  by_cases hy : y < p
  · simp only [hy, ↓reduceIte, Nat.mod_lt _ hp]
    congr 1
    have hcomp : ((a1 * a2) * ((a2Inv * a1Inv) % p)) % p = 1 := by
      calc ((a1 * a2) * ((a2Inv * a1Inv) % p)) % p
          = ((a1 * a2) * (a2Inv * a1Inv)) % p := Nat.mul_mod_mod _ _ _
        _ = (a1 * ((a2 * a2Inv) * a1Inv)) % p := by simp [Nat.mul_assoc]
        _ = (a1 * (((a2 * a2Inv) % p) * a1Inv % p)) % p := by
            rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
        _ = (a1 * (1 * a1Inv % p)) % p := by rw [h2]
        _ = (a1 * a1Inv) % p := by rw [Nat.one_mul, Nat.mul_mod_mod]
        _ = 1 := h1
    let u := (a2Inv * (((a1Inv * ((y + p - b1 % p) % p)) % p + p - b2 % p) % p)) % p
    have hu : u < p := Nat.mod_lt _ hp
    have hfwd : ((a1 * a2) * u + (a1 * b2 + b1) % p) % p = y := by
      have hm2 : (a2 * u + b2) % p = (a1Inv * ((y + p - b1 % p) % p)) % p :=
        mod_aff_right_inv hp h2 (Nat.mod_lt _ hp)
      have hm1 : (a1 * ((a2 * u + b2) % p) + b1) % p = y := by
        rw [hm2]; exact mod_aff_right_inv hp h1 hy
      calc ((a1 * a2) * u + (a1 * b2 + b1) % p) % p
          = ((a1 * a2) * u + (a1 * b2 + b1)) % p := Nat.add_mod_mod _ _ _
        _ = (a1 * (a2 * u + b2) + b1) % p := by
            congr 1; rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        _ = ((a1 * (a2 * u + b2)) % p + b1 % p) % p := Nat.add_mod _ _ _
        _ = ((a1 * ((a2 * u + b2) % p)) % p + b1 % p) % p := by rw [Nat.mul_mod_mod]
        _ = (a1 * ((a2 * u + b2) % p) + b1) % p := (Nat.add_mod _ _ _).symm
        _ = y := hm1
    have hback := mod_aff_left_inv hp hcomp hu (b := (a1 * b2 + b1) % p)
    rw [hfwd] at hback
    exact hback.symm
  · simp [hy]

def aglAvg (p : Nat) (invTab : List Nat) (μ : Nat → Int) (S : Nat) : Int :=
  sumList (List.range (p - 1)) (fun a0 =>
    sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b S)))

theorem aglAvg_inv {p : Nat} {invTab : List Nat} (hP : PrimeInvSpec p invTab)
    (μ : Nat → Int) (a b S : Nat) (ha1 : 1 ≤ a) (hap : a < p) :
    aglAvg p invTab μ (affMap p (invTab.getD a 0) b S) = aglAvg p invTab μ S := by
  have hp : 0 < p := by have := hP.p_ge; omega
  have hinvA := hP.inv_ok a ha1 hap
  unfold aglAvg
  have hcomp_step : ∀ a0 ∈ List.range (p - 1),
      sumList (List.range p) (fun b1 => μ (affMap p (invTab.getD (a0 + 1) 0) b1 (affMap p (invTab.getD a 0) b S))) =
      sumList (List.range p) (fun b2 => μ (affMap p (invTab.getD (((a0 + 1) * a) % p) 0) b2 S)) := by
    intro a0 ha0
    have ha0' : a0 < p - 1 := List.mem_range.mp ha0
    have hinv1 := hP.inv_ok (a0 + 1) (by omega) (by omega)
    have hprod_pos : 1 ≤ ((a0 + 1) * a) % p := by
      cases hzero : ((a0 + 1) * a) % p with
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      | zero =>
        exfalso
        have h1 : (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p = 0 := by
          rw [Nat.mul_mod, hzero, Nat.zero_mul, Nat.zero_mod]
        have h2 : (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p = 1 := by
          calc (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p
              = ((a0 + 1) * ((a * invTab.getD a 0) * invTab.getD (a0 + 1) 0)) % p := by simp [Nat.mul_assoc]
            _ = ((a0 + 1) * (((a * invTab.getD a 0) % p) * invTab.getD (a0 + 1) 0 % p)) % p := by
                rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
            _ = ((a0 + 1) * (1 * invTab.getD (a0 + 1) 0 % p)) % p := by rw [hinvA.2.2]
            _ = ((a0 + 1) * invTab.getD (a0 + 1) 0) % p := by rw [Nat.one_mul, Nat.mul_mod_mod]
            _ = 1 := hinv1.2.2
        omega
    have hprod_lt : ((a0 + 1) * a) % p < p := Nat.mod_lt _ hp
    have hinvP := hP.inv_ok (((a0 + 1) * a) % p) hprod_pos hprod_lt
    have hinv_eq : (invTab.getD a 0 * invTab.getD (a0 + 1) 0) % p = invTab.getD (((a0 + 1) * a) % p) 0 := by
      let c := invTab.getD (((a0 + 1) * a) % p) 0
      let d := (invTab.getD a 0 * invTab.getD (a0 + 1) 0) % p
      have hd_inv : (((a0 + 1) * a) % p * d) % p = 1 := by
        calc (((a0 + 1) * a) % p * d) % p
            = (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p := by
              rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
          _ = ((a0 + 1) * ((a * invTab.getD a 0) * invTab.getD (a0 + 1) 0)) % p := by simp [Nat.mul_assoc]
          _ = ((a0 + 1) * invTab.getD (a0 + 1) 0) % p := by
              rw [← Nat.mul_mod_mod (a0 + 1), ← Nat.mod_mul_mod (a * invTab.getD a 0), hinvA.2.2, Nat.one_mul, Nat.mul_mod_mod]
          _ = 1 := hinv1.2.2
      calc d = (1 * d) % p := by rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.mod_lt _ hp)]
        _ = (((((a0 + 1) * a) % p * c) % p) * d) % p := by rw [hinvP.2.2]
        _ = ((((a0 + 1) * a) % p * c) * d) % p := Nat.mod_mul_mod _ _ _
        _ = (c * (((a0 + 1) * a) % p * d)) % p := by
            congr 1; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = (c * ((((a0 + 1) * a) % p * d) % p)) % p := (Nat.mul_mod_mod _ _ _).symm
        _ = (c * 1) % p := by rw [hd_inv]
        _ = c := by rw [Nat.mul_one, Nat.mod_eq_of_lt hinvP.2.1]
    have hrew : sumList (List.range p) (fun b1 => μ (affMap p (invTab.getD (a0 + 1) 0) b1 (affMap p (invTab.getD a 0) b S))) =
        sumList (List.range p) (fun b1 => μ (affMap p (invTab.getD (((a0 + 1) * a) % p) 0) (((a0 + 1) * b + b1) % p) S)) := by
      apply sumList_congr
      intro b1 _
      rw [affMap_comp hp hinv1.2.2 hinvA.2.2, hinv_eq]
    rw [hrew]
    exact sumList_range_bij p (fun b1 => ((a0 + 1) * b + b1) % p) (fun b2 => (b2 + p - ((a0 + 1) * b) % p) % p)
      (fun b2 => μ (affMap p (invTab.getD (((a0 + 1) * a) % p) 0) b2 S))
      (by intro b1 hb1
          refine ⟨Nat.mod_lt _ hp, ?_⟩
          have h0 := mod_aff_left_inv hp (a := 1) (aInv := 1) (b := (a0 + 1) * b) (Nat.mod_eq_of_lt (by omega)) hb1
          simpa [Nat.one_mul, Nat.add_comm] using h0)
      (by intro b2 hb2
          refine ⟨Nat.mod_lt _ hp, ?_⟩
          have h0 := mod_aff_right_inv hp (a := 1) (aInv := 1) (b := (a0 + 1) * b) (Nat.mod_eq_of_lt (by omega)) hb2
          simpa [Nat.one_mul, Nat.add_comm] using h0)
  rw [sumList_congr hcomp_step]
  have hbijA := sumList_range_bij (p - 1)
    (fun a0 => (((a0 + 1) * a) % p) - 1)
    (fun c0 => (((c0 + 1) * invTab.getD a 0) % p) - 1)
    (fun c0 => sumList (List.range p) (fun b2 => μ (affMap p (invTab.getD (c0 + 1) 0) b2 S)))
    (by
      intro a0 ha0
      have hinv1 := hP.inv_ok (a0 + 1) (by omega) (by omega)
      have hnz : 1 ≤ ((a0 + 1) * a) % p := by
        cases hz : ((a0 + 1) * a) % p with
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        | zero =>
          exfalso
          have h1 : (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p = 0 := by
            rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          have h2 : (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p = 1 := by
            calc (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p
                = ((a0 + 1) * ((a * invTab.getD a 0) * invTab.getD (a0 + 1) 0)) % p := by simp [Nat.mul_assoc]
              _ = ((a0 + 1) * invTab.getD (a0 + 1) 0) % p := by
                  rw [← Nat.mul_mod_mod (a0 + 1), ← Nat.mod_mul_mod (a * invTab.getD a 0), hinvA.2.2, Nat.one_mul, Nat.mul_mod_mod]
              _ = 1 := hinv1.2.2
          omega
      have hlt : ((a0 + 1) * a) % p < p := Nat.mod_lt _ hp
      refine ⟨by omega, ?_⟩
      have heq1 : ((a0 + 1) * a) % p - 1 + 1 = ((a0 + 1) * a) % p := by omega
      rw [heq1]
      have hback : (((a0 + 1) * a) % p * invTab.getD a 0) % p = a0 + 1 := by
        calc (((a0 + 1) * a) % p * invTab.getD a 0) % p
            = ((a0 + 1) * (a * invTab.getD a 0)) % p := by rw [Nat.mod_mul_mod, Nat.mul_assoc]
          _ = ((a0 + 1) * ((a * invTab.getD a 0) % p)) % p := (Nat.mul_mod_mod _ _ _).symm
          _ = (a0 + 1) % p := by rw [hinvA.2.2, Nat.mul_one]
          _ = a0 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hback]; omega)
    (by
      intro c0 hc0
      have hinvC := hP.inv_ok (c0 + 1) (by omega) (by omega)
      have hnz : 1 ≤ ((c0 + 1) * invTab.getD a 0) % p := by
        cases hz : ((c0 + 1) * invTab.getD a 0) % p with
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        | zero =>
          exfalso
          have h1 : (((c0 + 1) * invTab.getD a 0) * (a * invTab.getD (c0 + 1) 0)) % p = 0 := by
            rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
          have h2 : (((c0 + 1) * invTab.getD a 0) * (a * invTab.getD (c0 + 1) 0)) % p = 1 := by
            calc (((c0 + 1) * invTab.getD a 0) * (a * invTab.getD (c0 + 1) 0)) % p
                = ((c0 + 1) * ((a * invTab.getD a 0) * invTab.getD (c0 + 1) 0)) % p := by
                  congr 1; rw [Nat.mul_assoc, ← Nat.mul_assoc (invTab.getD a 0), Nat.mul_comm (invTab.getD a 0) a]
              _ = ((c0 + 1) * invTab.getD (c0 + 1) 0) % p := by
                  rw [← Nat.mul_mod_mod (c0 + 1), ← Nat.mod_mul_mod (a * invTab.getD a 0), hinvA.2.2, Nat.one_mul, Nat.mul_mod_mod]
              _ = 1 := hinvC.2.2
          omega
      have hlt : ((c0 + 1) * invTab.getD a 0) % p < p := Nat.mod_lt _ hp
      refine ⟨by omega, ?_⟩
      have heq1 : ((c0 + 1) * invTab.getD a 0) % p - 1 + 1 = ((c0 + 1) * invTab.getD a 0) % p := by omega
      rw [heq1]
      have hback : (((c0 + 1) * invTab.getD a 0) % p * a) % p = c0 + 1 := by
        calc (((c0 + 1) * invTab.getD a 0) % p * a) % p
            = ((c0 + 1) * (a * invTab.getD a 0)) % p := by
              rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (invTab.getD a 0) a]
          _ = ((c0 + 1) * ((a * invTab.getD a 0) % p)) % p := (Nat.mul_mod_mod _ _ _).symm
          _ = (c0 + 1) % p := by rw [hinvA.2.2, Nat.mul_one]
          _ = c0 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hback]; omega)
  rw [← hbijA]
  apply sumList_congr
  intro a0 ha0
  have ha0' : a0 < p - 1 := List.mem_range.mp ha0
  have hinv1 := hP.inv_ok (a0 + 1) (by omega) (by omega)
  have hnz : 1 ≤ ((a0 + 1) * a) % p := by
    cases hz : ((a0 + 1) * a) % p with
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    | zero =>
      exfalso
      have h1 : (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p = 0 := by
        rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
      have h2 : (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p = 1 := by
        calc (((a0 + 1) * a) * (invTab.getD a 0 * invTab.getD (a0 + 1) 0)) % p
            = ((a0 + 1) * ((a * invTab.getD a 0) * invTab.getD (a0 + 1) 0)) % p := by simp [Nat.mul_assoc]
          _ = ((a0 + 1) * invTab.getD (a0 + 1) 0) % p := by
              rw [← Nat.mul_mod_mod (a0 + 1), ← Nat.mod_mul_mod (a * invTab.getD a 0), hinvA.2.2, Nat.one_mul, Nat.mul_mod_mod]
          _ = 1 := hinv1.2.2
      omega
  have heq : ((a0 + 1) * a) % p - 1 + 1 = ((a0 + 1) * a) % p := by omega
  rw [heq]

theorem aglAvg_feasible {p r : Nat} {invTab : List Nat} {D : Int} {μ : Nat → Int}
    (hP : PrimeInvSpec p invTab) (hμ : CyclicLasserrePos p r D μ) :
    CyclicLasserrePos p r (((p - 1) * p : Nat) * D) (aglAvg p invTab μ) where
  D_pos := by
    have hp := hP.p_ge; have hD := hμ.D_pos
    have hposN : 0 < (p - 1) * p := Nat.mul_pos (by omega) (by omega)
    exact Int.mul_pos (int_ofNat_pos hposN) hD
  norm := by
    unfold aglAvg
    have h0 : ∀ a0 ∈ List.range (p - 1),
        sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b 0)) = (p : Int) * D := by
      intro a0 _
      have h1 : ∀ b ∈ List.range p, μ (affMap p (invTab.getD (a0 + 1) 0) b 0) = D := by
        intro b _; rw [affMap_zero, hμ.norm]
      rw [sumList_congr h1, sumList_const, List.length_range]
    rw [sumList_congr h0, sumList_const, List.length_range, ← Int.mul_assoc]
    simp [Int.natCast_mul]
  ap3_zero := by
    intro S hS
    have hp : 0 < p := by have := hP.p_ge; omega
    unfold aglAvg
    rw [← sumList_zero (List.range (p - 1))]
    apply sumList_congr; intro a0 ha0
    have ha0' : a0 < p - 1 := List.mem_range.mp ha0
    have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
    rw [← sumList_zero (List.range p)]
    apply sumList_congr; intro b _
    exact hμ.ap3_zero _ (has3APMod_affMap hp hinv.2.2 hS)
  bounds := by
    intro S _ hpop
    have hp : 0 < p := by have := hP.p_ge; omega
    unfold aglAvg
    constructor
    · apply sumList_nonneg; intro a0 ha0
      have ha0' : a0 < p - 1 := List.mem_range.mp ha0
      have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
      apply sumList_nonneg; intro b _
      have hpop' : popcountP p (affMap p (invTab.getD (a0 + 1) 0) b S) ≤ 2 * r := by
        rw [popcountP_affMap hp hinv.2.2]; exact hpop
      exact (hμ.bounds _ (isSubP_affMap _ _ _ _) hpop').1
    · have hle : sumList (List.range (p - 1)) (fun a0 =>
          sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b S))) ≤
          sumList (List.range (p - 1)) (fun _ => sumList (List.range p) (fun _ => D)) := by
        apply sumList_le; intro a0 ha0
        have ha0' : a0 < p - 1 := List.mem_range.mp ha0
        have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
        apply sumList_le; intro b _
        have hpop' : popcountP p (affMap p (invTab.getD (a0 + 1) 0) b S) ≤ 2 * r := by
          rw [popcountP_affMap hp hinv.2.2]; exact hpop
        exact (hμ.bounds _ (isSubP_affMap _ _ _ _) hpop').2
      simp only [sumList_const, List.length_range, ← Int.mul_assoc] at hle
      simpa [Int.natCast_mul] using hle
  sos := by
    intro poly hpoly
    have hp : 0 < p := by have := hP.p_ge; omega
    unfold aglAvg
    have hsw : sumList poly (fun ct1 => sumList poly (fun ct2 =>
        ct1.1 * ct2.1 * sumList (List.range (p - 1)) (fun a0 =>
          sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))))) =
      sumList (List.range (p - 1)) (fun a0 => sumList (List.range p) (fun b =>
        sumList (poly.map (fun ct => (ct.1, affMap p (invTab.getD (a0 + 1) 0) b ct.2))) (fun ct1 =>
          sumList (poly.map (fun ct => (ct.1, affMap p (invTab.getD (a0 + 1) 0) b ct.2))) (fun ct2 =>
            ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))))) := by
      have hinner : ∀ ct1 : Int × Nat,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * sumList (List.range (p - 1)) (fun a0 =>
            sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2))))) =
          sumList (List.range (p - 1)) (fun a0 => sumList (List.range p) (fun b =>
            sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2))))) := by
        intro ct1
        have h1 : ∀ ct2 : Int × Nat,
            ct1.1 * ct2.1 * sumList (List.range (p - 1)) (fun a0 =>
              sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))) =
            sumList (List.range (p - 1)) (fun a0 =>
              sumList (List.range p) (fun b => ct1.1 * ct2.1 * μ (affMap p (invTab.getD (a0 + 1) 0) b (ct1.2 ||| ct2.2)))) := by
          intro ct2
          rw [← sumList_mul_left]
          apply sumList_congr; intro a0 _; rw [← sumList_mul_left]
        rw [sumList_congr (fun ct2 _ => h1 ct2), sumList_swap]
        apply sumList_congr; intro a0 _; rw [sumList_swap]
      rw [sumList_congr (fun ct1 _ => hinner ct1), sumList_swap]
      apply sumList_congr; intro a0 _
      rw [sumList_swap]
      apply sumList_congr; intro b _
      rw [sumList_map]
      apply sumList_congr; intro ct1 _
      rw [sumList_map]
      apply sumList_congr; intro ct2 _
      rw [affMap_or]
    rw [hsw]
    apply sumList_nonneg; intro a0 ha0
    have ha0' : a0 < p - 1 := List.mem_range.mp ha0
    have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
    apply sumList_nonneg; intro b _
    apply hμ.sos
    intro ct hct
    rw [List.mem_map] at hct
    obtain ⟨ct0, hmem0, rfl⟩ := hct
    refine ⟨isSubP_affMap _ _ _ _, ?_⟩
    rw [popcountP_affMap hp hinv.2.2]
    exact (hpoly ct0 hmem0).2

theorem aglAvg_obj {p : Nat} {invTab : List Nat} (hP : PrimeInvSpec p invTab) (μ : Nat → Int) :
    (p : Int) * aglAvg p invTab μ 1 = ((p - 1) * p : Nat) * sumList (List.range p) (fun x => μ (1 <<< x)) := by
  have hp3 : 3 ≤ p := hP.p_ge
  have hp : 0 < p := by omega
  have h1 : ∀ x < p, affMap p 1 x 1 = 1 <<< x := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro y
    rw [affMap, testBit_setBitsFrom, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hy : y < p
    · simp only [hy, ↓reduceIte, Nat.one_mul]
      have hmod : (y + p - x % p) % p = 0 ↔ y = x := by
        rw [Nat.mod_eq_of_lt hx]
        by_cases hxy : x ≤ y
        · have : (y + p - x) % p = y - x := by
            have e : y + p - x = (y - x) + p := by omega
            calc (y + p - x) % p = ((y - x) + p) % p := congrArg (· % p) e
              _ = (y - x) % p := Nat.add_mod_right _ _
              _ = y - x := Nat.mod_eq_of_lt (by omega)
          rw [this]; omega
        · have : (y + p - x) % p = y + p - x := Nat.mod_eq_of_lt (by omega)
          rw [this]; omega
      cases hEq : decide (x = y) with
      | true =>
        have hxy := of_decide_eq_true hEq; subst hxy
        have hz : (x + p - x % p) % p = 0 := hmod.mpr rfl
        rw [hz, Nat.zero_mod]; rfl
      | false =>
        have hne : x ≠ y := of_decide_eq_false hEq
        have hnz : (y + p - x % p) % p ≠ 0 := fun hz => hne (hmod.mp hz).symm
        rw [Nat.mod_mod]
        cases hv : (y + p - x % p) % p with
        | zero => exact absurd hv hnz
        | succ k =>
          have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ k + 1 by omega)
            omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have hne : x ≠ y := by omega
      simp [hy, decide_eq_false hne]
  have hinv1 : invTab.getD 1 0 = 1 := by
    have h0 := hP.inv_ok 1 (by omega) (by omega)
    rw [Nat.one_mul, Nat.mod_eq_of_lt h0.2.1] at h0
    exact h0.2.2
  have hconst : sumList (List.range p) (fun x => aglAvg p invTab μ (1 <<< x)) = (p : Int) * aglAvg p invTab μ 1 := by
    have heq : ∀ x ∈ List.range p, aglAvg p invTab μ (1 <<< x) = aglAvg p invTab μ 1 := by
      intro x hx
      have hx' : x < p := List.mem_range.mp hx
      have h1' : 1 <<< x = affMap p (invTab.getD 1 0) x 1 := by rw [hinv1, h1 x hx']
      rw [h1']
      exact aglAvg_inv hP μ 1 x 1 (by omega) (by omega)
    rw [sumList_congr heq, sumList_const, List.length_range]
  rw [← hconst]
  unfold aglAvg
  rw [sumList_swap]
  have hinner : ∀ a0 ∈ List.range (p - 1),
      sumList (List.range p) (fun x => sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (1 <<< x)))) =
      (p : Int) * sumList (List.range p) (fun y => μ (1 <<< y)) := by
    intro a0 ha0
    have ha0' : a0 < p - 1 := List.mem_range.mp ha0
    have hinv := hP.inv_ok (a0 + 1) (by omega) (by omega)
    have hbit : ∀ x < p, ∀ b < p, affMap p (invTab.getD (a0 + 1) 0) b (1 <<< x) = 1 <<< (((a0 + 1) * x + b) % p) := by
      intro x hx b _
      apply Nat.eq_of_testBit_eq; intro y
      rw [affMap, testBit_setBitsFrom, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hy : y < p
      · simp only [hy, ↓reduceIte, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have hiff : (x = (invTab.getD (a0 + 1) 0 * ((y + p - b % p) % p)) % p) ↔ (((a0 + 1) * x + b) % p = y) := by
          constructor
          · intro h; rw [h]; exact mod_aff_right_inv hp hinv.2.2 hy
          · intro h; rw [← h]; exact (mod_aff_left_inv hp hinv.2.2 hx).symm
        by_cases hEq : ((a0 + 1) * x + b) % p = y
        · simp only [decide_eq_true hEq, decide_eq_true (hiff.mpr hEq)]
        · simp only [decide_eq_false hEq, decide_eq_false (fun h => hEq (hiff.mp h))]
      · have hne : ((a0 + 1) * x + b) % p ≠ y := by have := Nat.mod_lt ((a0 + 1) * x + b) hp; omega
        simp [hy, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false hne]
    have hstep : ∀ x ∈ List.range p,
        sumList (List.range p) (fun b => μ (affMap p (invTab.getD (a0 + 1) 0) b (1 <<< x))) =
        sumList (List.range p) (fun y => μ (1 <<< y)) := by
      intro x hx
      have hx' : x < p := List.mem_range.mp hx
      rw [sumList_congr (fun b hb => by rw [hbit x hx' b (List.mem_range.mp hb)])]
      exact sumList_range_bij p (fun b => ((a0 + 1) * x + b) % p) (fun y => (y + p - ((a0 + 1) * x) % p) % p)
        (fun y => μ (1 <<< y))
        (by intro b hb; refine ⟨Nat.mod_lt _ hp, ?_⟩
            have h0 := mod_aff_left_inv hp (a := 1) (aInv := 1) (b := (a0 + 1) * x) (Nat.mod_eq_of_lt (by omega)) hb
            simpa [Nat.one_mul, Nat.add_comm] using h0)
        (by intro y hy; refine ⟨Nat.mod_lt _ hp, ?_⟩
            have h0 := mod_aff_right_inv hp (a := 1) (aInv := 1) (b := (a0 + 1) * x) (Nat.mod_eq_of_lt (by omega)) hy
            simpa [Nat.one_mul, Nat.add_comm] using h0)
    rw [sumList_congr hstep, sumList_const, List.length_range]
  rw [sumList_congr hinner, sumList_const, List.length_range, ← Int.mul_assoc, Int.natCast_mul]
'''


LEAN_SECTION_4 = r'''
/-! ## 4. Exact Zero-Float Integer Degree-6 SOS Dual Verifier (`B0` + `B1` Integer Cosine/Sine) -/

inductive PairWit where
  | ap3 (a b c : Nat)
  | orb (a b oid : Nat)

inductive SOSTerm where
  | b0 (w : Int) (v0 : Int) (u : List Int)
  | b1 (w : Int) (a b : List Int)

structure DualCert where
  p : Nat
  invTab : List Nat
  reps : List Nat
  orbReps : List Nat
  repWits : List (Nat × Nat × Nat)
  pairWits : List (List (List PairWit))
  cosTab : List Int
  sinTab : List Int
  terms : List SOSTerm

def isSubPB (p S : Nat) : Bool := S < (1 <<< p)

theorem isSubP_of_isSubPB {p S : Nat} (h : isSubPB p S = true) : isSubP p S := by
  intro i hi
  unfold isSubPB at h
  have hlt : S < 2 ^ p := by simpa [Nat.one_shiftLeft] using of_decide_eq_true h
  by_cases hlti : i < p
  · exact hlti
  · exfalso
    have hpow : 2 ^ p ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : S / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hi

/-! ### Binary Positional Trie `ITrie2` (`O(log n)` kernel lookup/accumulate, capacity 1024) -/

inductive ITrie2 where
  | empty
  | node (v : Int) (l r : ITrie2)

def ITrie2.get : ITrie2 → Nat → Int
  | .empty, _ => 0
  | .node v l r, k =>
    if k == 0 then v
    else if k % 2 == 0 then l.get (k / 2)
    else r.get (k / 2)

def ITrie2.addAux : Nat → ITrie2 → Nat → Int → ITrie2
  | 0, .empty, _, d => .node d .empty .empty
  | 0, .node v l r, _, d => .node (v + d) l r
  | fuel + 1, .empty, k, d =>
    if k == 0 then .node d .empty .empty
    else if k % 2 == 0 then .node 0 (ITrie2.addAux fuel .empty (k / 2) d) .empty
    else .node 0 .empty (ITrie2.addAux fuel .empty (k / 2) d)
  | fuel + 1, .node v l r, k, d =>
    if k == 0 then .node (v + d) l r
    else if k % 2 == 0 then .node v (ITrie2.addAux fuel l (k / 2) d) r
    else .node v l (ITrie2.addAux fuel r (k / 2) d)

def ITrie2.add (t : ITrie2) (k : Nat) (d : Int) : ITrie2 := ITrie2.addAux 10 t k d

def ITrie2.ofNatListAux (i : Nat) (acc : ITrie2) : List Nat → ITrie2
  | [] => acc
  | x :: xs => ITrie2.ofNatListAux (i + 1) (acc.add i (x : Int)) xs

theorem ITrie2.get_empty (k : Nat) : ITrie2.empty.get k = 0 := rfl

theorem ITrie2.get_addAux : ∀ (fuel : Nat) (t : ITrie2) (k j : Nat) (d : Int),
    k < 2 ^ fuel →
    (ITrie2.addAux fuel t k d).get j = if j = k then t.get j + d else t.get j
  | 0, t, k, j, d, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    cases t with
    | empty =>
      unfold ITrie2.addAux ITrie2.get
      by_cases hj : j = 0
      · subst hj; simp
      · have hjb : (j == 0) = false := beq_false_of_ne hj
        simp only [hjb, Bool.false_eq_true, ↓reduceIte, hj]
        split <;> rfl
    | node v l r =>
      unfold ITrie2.addAux ITrie2.get
      by_cases hj : j = 0
      · subst hj; simp
      · have hjb : (j == 0) = false := beq_false_of_ne hj
        simp only [hjb, Bool.false_eq_true, ↓reduceIte, hj]
  | fuel + 1, t, k, j, d, hk => by
    by_cases hk0 : k = 0
    · subst hk0
      cases t with
      | empty =>
        unfold ITrie2.addAux ITrie2.get
        by_cases hj : j = 0
        · subst hj; simp
        · have hjb : (j == 0) = false := beq_false_of_ne hj
          simp only [beq_self_eq_true, ↓reduceIte, ITrie2.get, hjb, Bool.false_eq_true, hj]
          split <;> rfl
      | node v l r =>
        unfold ITrie2.addAux ITrie2.get
        by_cases hj : j = 0
        · subst hj; simp
        · have hjb : (j == 0) = false := beq_false_of_ne hj
          simp only [beq_self_eq_true, ↓reduceIte, hjb, Bool.false_eq_true, hj]
    · have hkb : (k == 0) = false := beq_false_of_ne hk0
      have hq : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have hStep : ∀ (v : Int) (l r : ITrie2),
          (if k % 2 == 0 then ITrie2.node v (ITrie2.addAux fuel l (k / 2) d) r
           else ITrie2.node v l (ITrie2.addAux fuel r (k / 2) d)).get j =
          if j = k then (ITrie2.node v l r).get j + d else (ITrie2.node v l r).get j := by
        intro v l r
        by_cases hkp : k % 2 = 0
        · have hkpb : (k % 2 == 0) = true := beq_iff_eq.mpr hkp
          simp only [hkpb, ↓reduceIte, ITrie2.get]
          by_cases hj0 : j = 0
          · subst hj0
            have hne : (0 : Nat) ≠ k := Ne.symm hk0
            simp [hne]
          · have hjb : (j == 0) = false := beq_false_of_ne hj0
            simp only [hjb, Bool.false_eq_true, ↓reduceIte]
            by_cases hjp : j % 2 = 0
            · have hjpb : (j % 2 == 0) = true := beq_iff_eq.mpr hjp
              simp only [hjpb, ↓reduceIte]
              rw [ITrie2.get_addAux fuel l (k / 2) (j / 2) d hq]
              have hiff : j / 2 = k / 2 ↔ j = k := by omega
              by_cases hEq : j = k
              · simp [hEq]
              · have hne2 : j / 2 ≠ k / 2 := fun h => hEq (hiff.mp h)
                simp [hEq, hne2]
            · have hjpb : (j % 2 == 0) = false := beq_false_of_ne hjp
              have hne : j ≠ k := by omega
              simp [hjpb, hne]
        · have hkpb : (k % 2 == 0) = false := beq_false_of_ne hkp
          simp only [hkpb, Bool.false_eq_true, ↓reduceIte, ITrie2.get]
          by_cases hj0 : j = 0
          · subst hj0
            have hne : (0 : Nat) ≠ k := Ne.symm hk0
            simp [hne]
          · have hjb : (j == 0) = false := beq_false_of_ne hj0
            simp only [hjb, Bool.false_eq_true, ↓reduceIte]
            by_cases hjp : j % 2 = 0
            · have hjpb : (j % 2 == 0) = true := beq_iff_eq.mpr hjp
              have hne : j ≠ k := by omega
              simp [hjpb, hne]
            · have hjpb : (j % 2 == 0) = false := beq_false_of_ne hjp
              simp only [hjpb, Bool.false_eq_true, ↓reduceIte]
              rw [ITrie2.get_addAux fuel r (k / 2) (j / 2) d hq]
              have hiff : j / 2 = k / 2 ↔ j = k := by omega
              by_cases hEq : j = k
              · simp [hEq]
              · have hne2 : j / 2 ≠ k / 2 := fun h => hEq (hiff.mp h)
                simp [hEq, hne2]
      cases t with
      | empty =>
        have hempty : (ITrie2.node 0 .empty .empty).get j = ITrie2.empty.get j := by
          unfold ITrie2.get
          split
          · rfl
          · split <;> rfl
        unfold ITrie2.addAux
        simp only [hkb, Bool.false_eq_true, ↓reduceIte]
        have hs := hStep 0 .empty .empty
        rw [hempty] at hs
        exact hs
      | node v l r =>
        unfold ITrie2.addAux
        simp only [hkb, Bool.false_eq_true, ↓reduceIte]
        exact hStep v l r

theorem ITrie2.get_add (t : ITrie2) (k j : Nat) (d : Int) (hk : k < 1024) :
    (t.add k d).get j = if j = k then t.get j + d else t.get j :=
  ITrie2.get_addAux 10 t k j d hk

theorem ITrie2.get_ofNatListAux : ∀ (L : List Nat) (i : Nat) (acc : ITrie2) (j : Nat),
    i + L.length ≤ 1024 →
    (ITrie2.ofNatListAux i acc L).get j =
      if i ≤ j ∧ j < i + L.length then acc.get j + (L.getD (j - i) 0 : Int) else acc.get j
  | [], i, acc, j, _ => by
    unfold ITrie2.ofNatListAux
    simp
  | x :: xs, i, acc, j, hlen => by
    unfold ITrie2.ofNatListAux
    simp only [List.length_cons] at hlen ⊢
    rw [ITrie2.get_ofNatListAux xs (i + 1) (acc.add i (x : Int)) j (by omega)]
    rw [ITrie2.get_add acc i j (x : Int) (by omega)]
    by_cases hji : j = i
    · subst hji
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + xs.length) := by omega
      have h2 : j ≤ j ∧ j < j + (xs.length + 1) := by omega
      simp [h1, h2]
    · by_cases hmem : i + 1 ≤ j ∧ j < i + 1 + xs.length
      · have h2 : i ≤ j ∧ j < i + (xs.length + 1) := by omega
        have hsub : j - i = (j - (i + 1)) + 1 := by omega
        simp only [hmem, h2, hji, ↓reduceIte, hsub, List.getD_cons_succ]
      · have h2 : ¬ (i ≤ j ∧ j < i + (xs.length + 1)) := by omega
        simp [hmem, h2, hji]

theorem ITrie2.get_ofNatList (L : List Nat) (j : Nat) (hlen : L.length ≤ 1024) (hj : j < L.length) :
    (ITrie2.ofNatListAux 0 .empty L).get j = (L.getD j 0 : Int) := by
  rw [ITrie2.get_ofNatListAux L 0 .empty j (by omega)]
  simp [hj, ITrie2.get_empty]

def checkPairWit (p : Nat) (invTab orbReps : List Nat) (mask : Nat) : PairWit → Bool
  | .ap3 a b c =>
      decide (a < p) && decide (b < p) && decide (c < p) &&
      (a != b) && (a != c) && (b != c) &&
      (((a + c) % p) == ((2 * b) % p)) &&
      mask.testBit a && mask.testBit b && mask.testBit c
  | .orb a b oid =>
      decide (1 ≤ a) && decide (a < p) && decide (b < p) && decide (oid < orbReps.length) &&
      (affMap p (invTab.getD a 0) b mask == orbReps.getD oid 0)

def checkPairWitFast (p : Nat) (invTab : List Nat) (nOrbs : Nat) (orbTrie : ITrie2) (mask : Nat) : PairWit → Bool
  | .ap3 a b c =>
      decide (a < p) && decide (b < p) && decide (c < p) &&
      (a != b) && (a != c) && (b != c) &&
      (((a + c) % p) == ((2 * b) % p)) &&
      mask.testBit a && mask.testBit b && mask.testBit c
  | .orb a b oid =>
      decide (1 ≤ a) && decide (a < p) && decide (b < p) && decide (oid < nOrbs) &&
      ((affMap p (invTab.getD a 0) b mask : Int) == orbTrie.get oid)

theorem checkPairWit_of_fast (p : Nat) (invTab orbReps : List Nat) (hlen : orbReps.length ≤ 1024)
    (mask : Nat) (pw : PairWit)
    (h : checkPairWitFast p invTab orbReps.length (ITrie2.ofNatListAux 0 .empty orbReps) mask pw = true) :
    checkPairWit p invTab orbReps mask pw = true := by
  cases pw with
  | ap3 a b c => exact h
  | orb a b oid =>
    simp only [checkPairWitFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [ITrie2.get_ofNatList orbReps oid hlen h.1.2] at h
    have heq : affMap p (invTab.getD a 0) b mask = orbReps.getD oid 0 := Int.ofNat.inj h.2
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨h.1, heq⟩

def autoCorr (p : Nat) (f g : List Int) : List Int :=
  (List.range p).map (fun t =>
    sumList (List.range p) (fun k => f.getD k 0 * g.getD ((k + t) % p) 0))

def addRowB0 (c : DualCert) (w v0 : Int) (u : List Int) (acc : ITrie2) : ITrie2 :=
  let pI : Int := (c.p : Int)
  let acc := acc.add 0 (w * v0 * v0)
  let acc := (List.range c.reps.length).foldl (fun a j =>
    let uj := u.getD j 0
    if uj == 0 then a else
      let oid := (c.repWits.getD j (1, 0, 0)).2.2
      a.add oid (w * (2 * pI * v0 * uj))) acc
  (List.range c.reps.length).foldl (fun a i =>
    let ui := u.getD i 0
    if ui == 0 then a else
      let row_i := c.pairWits.getD i []
      (List.range (c.reps.length - i)).foldl (fun a2 dj =>
        let j := i + dj
        let uj := u.getD j 0
        if uj == 0 then a2 else
          let mult : Int := w * pI * ui * uj * (if i == j then 1 else 2)
          let pw_ij := row_i.getD dj []
          pw_ij.foldl (fun a3 pw =>
            match pw with
            | .ap3 _ _ _ => a3
            | .orb _ _ oid => a3.add oid mult) a2) a) acc

def addRowB1 (c : DualCert) (rcc rcs rsc rss : List Int) (w : Int) (av bv : List Int) (acc : ITrie2) : ITrie2 :=
  (List.range c.reps.length).foldl (fun a i =>
    let ai := av.getD i 0; let bi := bv.getD i 0
    if ai == 0 && bi == 0 then a else
      let row_i := c.pairWits.getD i []
      (List.range (c.reps.length - i)).foldl (fun a2 dj =>
        let j := i + dj
        let aj := av.getD j 0; let bj := bv.getD j 0
        if aj == 0 && bj == 0 then a2 else
          let mult : Int := w * (if i == j then 1 else 2)
          let aa := ai * aj; let ab := ai * bj; let ba := bi * aj; let bb := bi * bj
          let pw_ij := row_i.getD dj []
          (List.range c.p).foldl (fun a3 t =>
            match pw_ij.getD t (.ap3 0 0 0) with
            | .ap3 _ _ _ => a3
            | .orb _ _ oid =>
                let val := aa * rcc.getD t 0 + ab * rcs.getD t 0 + ba * rsc.getD t 0 + bb * rss.getD t 0
                a3.add oid (mult * val)) a2) a) acc

def evalB0Direct (c : DualCert) (v0 : Int) (u : List Int) (y : Nat → Int) : Int :=
  let pI : Int := (c.p : Int)
  v0 * v0 * y 0 +
  sumList (List.range c.reps.length) (fun j =>
    2 * pI * v0 * u.getD j 0 * y (c.repWits.getD j (1, 0, 0)).2.2) +
  sumList (List.range c.reps.length) (fun i =>
    sumList (List.range (c.reps.length - i)) (fun dj =>
      let j := i + dj
      let mult : Int := pI * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
      let pw_ij := (c.pairWits.getD i []).getD dj []
      sumList (List.range c.p) (fun t =>
        match pw_ij.getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => mult * y oid)))

def evalB1Direct (c : DualCert) (rcc rcs rsc rss : List Int) (av bv : List Int) (y : Nat → Int) : Int :=
  sumList (List.range c.reps.length) (fun i =>
    sumList (List.range (c.reps.length - i)) (fun dj =>
      let j := i + dj
      let mult : Int := if i == j then 1 else 2
      let ai := av.getD i 0; let bi := bv.getD i 0
      let aj := av.getD j 0; let bj := bv.getD j 0
      let aa := ai * aj; let ab := ai * bj; let ba := bi * aj; let bb := bi * bj
      let pw_ij := (c.pairWits.getD i []).getD dj []
      sumList (List.range c.p) (fun t =>
        match pw_ij.getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid =>
            mult * (aa * rcc.getD t 0 + ab * rcs.getD t 0 + ba * rsc.getD t 0 + bb * rss.getD t 0) * y oid)))

def checkDualCert (c : DualCert) (num ubDen : Int) : Bool :=
  let m := c.reps.length
  let nOrbs := c.orbReps.length
  let orbTrie := ITrie2.ofNatListAux 0 .empty c.orbReps
  checkPrimeInv c.p c.invTab &&
  decide (2 ≤ nOrbs) &&
  decide (nOrbs ≤ 1024) &&
  (c.orbReps.getD 0 99 == 0) &&
  (c.orbReps.getD 1 99 == 1) &&
  (c.reps.all (fun r => isSubPB c.p r && decide (popcountP c.p r ≤ 3))) &&
  (c.orbReps.all (fun o => isSubPB c.p o && decide (popcountP c.p o ≤ 6))) &&
  decide (c.repWits.length == m) &&
  decide (c.pairWits.length == m) &&
  decide (c.cosTab.length == c.p) &&
  decide (c.sinTab.length == c.p) &&
  ((List.range m).all (fun j =>
    let (a, b, oid) := c.repWits.getD j (0, 0, nOrbs)
    decide (1 ≤ a) && decide (a < c.p) && decide (b < c.p) && decide (oid < nOrbs) &&
    ((affMap c.p (c.invTab.getD a 0) b (c.reps.getD j 0) : Int) == orbTrie.get oid))) &&
  ((List.range m).all (fun i =>
    let row_i := c.pairWits.getD i []
    decide (row_i.length == m - i) &&
    ((List.range (m - i)).all (fun dj =>
      let j := i + dj
      let pw_ij := row_i.getD dj []
      decide (pw_ij.length == c.p) &&
      ((List.range c.p).all (fun t =>
        checkPairWitFast c.p c.invTab nOrbs orbTrie
          (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))
          (pw_ij.getD t (.ap3 0 0 0)))))))) &&
  (c.terms.all (fun t => match t with | .b0 w _ _ => decide (0 ≤ w) | .b1 w _ _ => decide (0 ≤ w))) &&
  (let rcc := autoCorr c.p c.cosTab c.cosTab
   let rcs := autoCorr c.p c.cosTab c.sinTab
   let rsc := autoCorr c.p c.sinTab c.cosTab
   let rss := autoCorr c.p c.sinTab c.sinTab
   let tot := c.terms.foldl (fun acc t =>
     match t with
     | .b0 w v0 u => addRowB0 c w v0 u acc
     | .b1 w av bv => addRowB1 c rcc rcs rsc rss w av bv acc) ITrie2.empty
   let B := -tot.get 1
   let posSlack := sumList (List.range (nOrbs - 2)) (fun k0 =>
     let v := tot.get (k0 + 2)
     if 0 < v then v else 0)
   let A := tot.get 0 + posSlack
   decide (0 < ubDen) && decide (0 < B) && decide ((c.p : Int) * A * ubDen ≤ num * B))

private theorem dot_trie_add (nOrbs : Nat) (hn : nOrbs ≤ 1024) (acc : ITrie2) (idx : Nat) (delta : Int) (y : Nat → Int)
    (hidx : idx < nOrbs) :
    sumList (List.range nOrbs) (fun k => (acc.add idx delta).get k * y k) =
      sumList (List.range nOrbs) (fun k => acc.get k * y k) + delta * y idx := by
  have hidx1024 : idx < 1024 := by omega
  have h1 : ∀ k ∈ List.range nOrbs,
      (acc.add idx delta).get k * y k =
        acc.get k * y k + (if k = idx then delta * y idx else 0) := by
    intro k _
    rw [ITrie2.get_add acc idx k delta hidx1024]
    by_cases hki : k = idx
    · subst hki; simp only [↓reduceIte, Int.add_mul]
    · simp only [hki, ↓reduceIte, Int.add_zero]
  rw [sumList_congr h1, sumList_add]
  congr 1
  have hdelta : ∀ n : Nat, idx < n →
      sumList (List.range n) (fun k => if k = idx then delta * y idx else 0) = delta * y idx := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro hlt
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      by_cases hmi : m = idx
      · subst hmi
        have hzero : sumList (List.range m) (fun k => if k = m then delta * y m else 0) = 0 := by
          apply sumList_eq_zero; intro k hk
          have : k < m := List.mem_range.mp hk
          simp [show k ≠ m by omega]
        rw [hzero, Int.zero_add]; simp
      · have h0 : (if m = idx then delta * y idx else 0) = 0 := by simp [hmi]
        rw [ih (by omega), h0, Int.add_zero]
  exact hdelta nOrbs hidx

private theorem dot_addRowB0 (c : DualCert) (w v0 : Int) (u : List Int) (y : Nat → Int)
    (hrep : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (hn2 : 2 ≤ c.orbReps.length) (hn1024 : c.orbReps.length ≤ 1024) (acc : ITrie2) :
    sumList (List.range c.orbReps.length) (fun k => (addRowB0 c w v0 u acc).get k * y k) =
      sumList (List.range c.orbReps.length) (fun k => acc.get k * y k) + w * evalB0Direct c v0 u y := by
  let nO := c.orbReps.length
  let m := c.reps.length
  let pI : Int := (c.p : Int)
  have hfold_gen : ∀ {α : Type} (L : List α) (step : ITrie2 → α → ITrie2) (val : α → Int) (a0 : ITrie2),
      (∀ a x, x ∈ L →
        sumList (List.range nO) (fun k => (step a x).get k * y k) =
          sumList (List.range nO) (fun k => a.get k * y k) + val x) →
      sumList (List.range nO) (fun k => (L.foldl step a0).get k * y k) =
        sumList (List.range nO) (fun k => a0.get k * y k) + sumList L val := by
    intro α L step val
    induction L with
    | nil => intro a0 _; simp [sumList]
    | cons x xs ih =>
      intro a0 hst
      have h1d := hst a0 x (List.mem_cons_self ..)
      have h2d := ih (step a0 x) (fun a z hz => hst a z (List.mem_cons_of_mem x hz))
      simp only [List.foldl_cons, sumList]
      rw [h2d, h1d]; omega
  unfold addRowB0 evalB0Direct
  let a1 := acc.add 0 (w * v0 * v0)
  have ha1_dot : sumList (List.range nO) (fun k => a1.get k * y k) =
      sumList (List.range nO) (fun k => acc.get k * y k) + w * (v0 * v0 * y 0) := by
    rw [dot_trie_add nO hn1024 acc 0 (w * v0 * v0) y (by omega)]; simp [Int.mul_assoc]
  let a2 := (List.range m).foldl (fun a j =>
    let uj := u.getD j 0
    if uj == 0 then a else
      let oid := (c.repWits.getD j (1, 0, 0)).2.2
      a.add oid (w * (2 * pI * v0 * uj))) a1
  have ha2 := hfold_gen (List.range m)
    (fun a j => let uj := u.getD j 0; if uj == 0 then a else
      let oid := (c.repWits.getD j (1, 0, 0)).2.2
      a.add oid (w * (2 * pI * v0 * uj)))
    (fun j => w * (2 * pI * v0 * u.getD j 0 * y (c.repWits.getD j (1, 0, 0)).2.2)) a1
    (by
      intro a j hj
      have hj' : j < m := List.mem_range.mp hj
      by_cases huz : u.getD j 0 = 0
      · simp only [huz, beq_self_eq_true, ↓reduceIte]; simp
      · have hne : (u.getD j 0 == 0) = false := beq_false_of_ne huz
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [dot_trie_add nO hn1024 a _ _ y (hrep j hj')]
        simp [Int.mul_assoc])
  have ha3 := hfold_gen (List.range m)
    (fun a i =>
      let ui := u.getD i 0
      if ui == 0 then a else
        let row_i := c.pairWits.getD i []
        (List.range (m - i)).foldl (fun a2 dj =>
          let j := i + dj
          let uj := u.getD j 0
          if uj == 0 then a2 else
            let mult : Int := w * pI * ui * uj * (if i == j then 1 else 2)
            let pw_ij := row_i.getD dj []
            pw_ij.foldl (fun a3 pw =>
              match pw with
              | .ap3 _ _ _ => a3
              | .orb _ _ oid => a3.add oid mult) a2) a)
    (fun i => w * sumList (List.range (m - i)) (fun dj =>
      let j := i + dj
      let mult : Int := pI * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
      let pw_ij := (c.pairWits.getD i []).getD dj []
      sumList (List.range c.p) (fun t =>
        match pw_ij.getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => mult * y oid))) a2
    (by
      intro a i hi
      have hi' : i < m := List.mem_range.mp hi
      by_cases hui : u.getD i 0 = 0
      · have h0 : sumList (List.range (m - i)) (fun dj =>
            let j := i + dj
            let mult : Int := pI * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
            let pw_ij := (c.pairWits.getD i []).getD dj []
            sumList (List.range c.p) (fun t =>
              match pw_ij.getD t (.ap3 0 0 0) with
              | .ap3 _ _ _ => 0
              | .orb _ _ oid => mult * y oid)) = 0 := by
          apply sumList_eq_zero; intro dj _
          apply sumList_eq_zero; intro t _
          split
          · rfl
          · rw [hui]; simp
        have hbt : (u.getD i 0 == 0) = true := beq_iff_eq.mpr hui
        simp only [hbt, ↓reduceIte]
        rw [h0, Int.mul_zero, Int.add_zero]
      · have hneI : (u.getD i 0 == 0) = false := beq_false_of_ne hui
        simp only [hneI, Bool.false_eq_true, ↓reduceIte]
        rw [← sumList_mul_left]
        apply hfold_gen (List.range (m - i)) _ _ a
        intro a' dj hdj
        have hdj' : dj < m - i := List.mem_range.mp hdj
        by_cases huj : u.getD (i + dj) 0 = 0
        · have h0 : sumList (List.range c.p) (fun t =>
              match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
              | .ap3 _ _ _ => 0
              | .orb _ _ oid => pI * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2) * y oid) = 0 := by
            apply sumList_eq_zero; intro t _
            split
            · rfl
            · rw [huj]; simp
          have hbtJ : (u.getD (i + dj) 0 == 0) = true := beq_iff_eq.mpr huj
          simp only [hbtJ, ↓reduceIte]
          rw [h0, Int.mul_zero, Int.add_zero]
        · have hneJ : (u.getD (i + dj) 0 == 0) = false := beq_false_of_ne huj
          simp only [hneJ, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hlen_pw, hmem_pw⟩ := hpw i hi' dj hdj'
          have hpw_res := hfold_gen ((c.pairWits.getD i []).getD dj [])
            (fun a3 pw => match pw with
              | .ap3 _ _ _ => a3
              | .orb _ _ oid => a3.add oid (w * pI * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2)))
            (fun pw => match pw with
              | .ap3 _ _ _ => 0
              | .orb _ _ oid => w * (pI * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2) * y oid))
            a'
            (by
              intro a3 pw hpw_in
              have hok := hmem_pw pw hpw_in
              cases pw with
              | ap3 _ _ _ => simp
              | orb _ _ oid =>
                rw [dot_trie_add nO hn1024 a3 oid _ y hok]
                simp [Int.mul_assoc])
          rw [hpw_res, ← sumList_mul_left]
          congr 1
          have hidx : ∀ (L : List PairWit) (f : PairWit → Int),
              sumList L f = sumList (List.range L.length) (fun t => f (L.getD t (.ap3 0 0 0))) := by
            intro L f
            induction L with
            | nil => rfl
            | cons z zs ih =>
              simp only [sumList, List.length_cons, List.range_succ_eq_map, sumList_cons, sumList_map]
              congr 1
          rw [hidx, hlen_pw]
          apply sumList_congr; intro t _
          cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) <;> simp)
  have h2_eq := ha2
  have h3_eq := ha3
  rw [sumList_mul_left] at h2_eq h3_eq
  dsimp only [pI, m, nO, a1, a2] at h3_eq h2_eq ha1_dot ⊢
  rw [h3_eq, h2_eq, ha1_dot, Int.mul_add, Int.mul_add]
  omega

private theorem dot_addRowB1 (c : DualCert) (rcc rcs rsc rss : List Int) (w : Int) (av bv : List Int)
    (y : Nat → Int)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (hn1024 : c.orbReps.length ≤ 1024) (acc : ITrie2) :
    sumList (List.range c.orbReps.length) (fun k => (addRowB1 c rcc rcs rsc rss w av bv acc).get k * y k) =
      sumList (List.range c.orbReps.length) (fun k => acc.get k * y k) + w * evalB1Direct c rcc rcs rsc rss av bv y := by
  let nO := c.orbReps.length
  let m := c.reps.length
  have hfold_gen : ∀ {α : Type} (L : List α) (step : ITrie2 → α → ITrie2) (val : α → Int) (a0 : ITrie2),
      (∀ a x, x ∈ L →
        sumList (List.range nO) (fun k => (step a x).get k * y k) =
          sumList (List.range nO) (fun k => a.get k * y k) + val x) →
      sumList (List.range nO) (fun k => (L.foldl step a0).get k * y k) =
        sumList (List.range nO) (fun k => a0.get k * y k) + sumList L val := by
    intro α L step val
    induction L with
    | nil => intro a0 _; simp [sumList]
    | cons x xs ih =>
      intro a0 hst
      have h1d := hst a0 x (List.mem_cons_self ..)
      have h2d := ih (step a0 x) (fun a z hz => hst a z (List.mem_cons_of_mem x hz))
      simp only [List.foldl_cons, sumList]
      rw [h2d, h1d]; omega
  unfold addRowB1 evalB1Direct
  rw [← sumList_mul_left]
  apply hfold_gen (List.range m) _ _ acc
  intro a i hi
  have hi' : i < m := List.mem_range.mp hi
  by_cases hzi : av.getD i 0 = 0 ∧ bv.getD i 0 = 0
  · have h0 : sumList (List.range (m - i)) (fun dj =>
        sumList (List.range c.p) (fun t =>
          match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => 0
          | .orb _ _ oid =>
              (if i == i + dj then 1 else 2) *
              (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
               bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0) * y oid)) = 0 := by
      apply sumList_eq_zero; intro dj _
      apply sumList_eq_zero; intro t _
      split
      · rfl
      · rw [hzi.1, hzi.2]; simp
    have hbtI : (av.getD i 0 == 0 && bv.getD i 0 == 0) = true := by
      rw [beq_iff_eq.mpr hzi.1, beq_iff_eq.mpr hzi.2]; rfl
    simp only [hbtI, ↓reduceIte]
    rw [h0, Int.mul_zero, Int.add_zero]
  · have hcond : (av.getD i 0 == 0 && bv.getD i 0 == 0) = false := by
      cases h1 : (av.getD i 0 == 0) <;> cases h2 : (bv.getD i 0 == 0) <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [← sumList_mul_left]
    apply hfold_gen (List.range (m - i)) _ _ a
    intro a' dj hdj
    have hdj' : dj < m - i := List.mem_range.mp hdj
    by_cases hzj : av.getD (i + dj) 0 = 0 ∧ bv.getD (i + dj) 0 = 0
    · have h0 : sumList (List.range c.p) (fun t =>
          match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => 0
          | .orb _ _ oid =>
              (if i == i + dj then 1 else 2) *
              (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
               bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0) * y oid) = 0 := by
        apply sumList_eq_zero; intro t _
        split
        · rfl
        · rw [hzj.1, hzj.2]; simp
      have hbtJ : (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) = true := by
        rw [beq_iff_eq.mpr hzj.1, beq_iff_eq.mpr hzj.2]; rfl
      simp only [hbtJ, ↓reduceIte]
      rw [h0, Int.mul_zero, Int.add_zero]
    · have hcondJ : (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) = false := by
        cases h1 : (av.getD (i + dj) 0 == 0) <;> cases h2 : (bv.getD (i + dj) 0 == 0) <;> simp_all
      simp only [hcondJ, Bool.false_eq_true, ↓reduceIte]
      rw [← sumList_mul_left]
      obtain ⟨hlen_pw, hmem_pw⟩ := hpw i hi' dj hdj'
      apply hfold_gen (List.range c.p) _ _ a'
      intro a3 t ht
      have ht' : t < c.p := List.mem_range.mp ht
      have hpw_mem : ((c.pairWits.getD i []).getD dj []).getD t (PairWit.ap3 0 0 0) ∈ (c.pairWits.getD i []).getD dj [] :=
        getD_mem _ t (PairWit.ap3 0 0 0) (by omega)
      have hok := hmem_pw _ hpw_mem
      cases hpw_eq : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
      | ap3 _ _ _ => simp
      | orb _ _ oid =>
        rw [hpw_eq] at hok
        rw [dot_trie_add nO hn1024 a3 oid _ y hok]
        simp [Int.mul_assoc]
'''


LEAN_SECTION_4B = r'''
private theorem shiftMask_shiftMask {p : Nat} (hp : 2 ≤ p) (t1 t2 S : Nat) :
    shiftMask p t1 (shiftMask p t2 S) = shiftMask p ((t1 + t2) % p) S := by
  have hp0 : 0 < p := by omega
  have h1 : (1 * 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
  unfold shiftMask
  have hcomp := affMap_comp hp0 h1 h1 S (b1 := t1) (b2 := t2)
  simpa [Nat.one_mul, Nat.add_comm, Nat.mod_eq_of_lt (show 1 < p by omega)] using hcomp

private theorem shift_symm {p : Nat} (hp : 2 ≤ p) (t A B : Nat) (hA : isSubP p A) :
    shiftMask p t (B ||| shiftMask p ((p - t % p) % p) A) = A ||| shiftMask p t B := by
  have hp0 : 0 < p := by omega
  rw [shiftMask, affMap_or]
  have h0 : shiftMask p t (shiftMask p ((p - t % p) % p) A) = A := by
    rw [shiftMask_shiftMask hp]
    have hmod : (t + (p - t % p) % p) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod]
      have ht : t % p < p := Nat.mod_lt t hp0
      cases ht0 : t % p with
      | zero => simp [Nat.mod_self]
      | succ k =>
        have hlt : p - (k + 1) < p := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1' : k + 1 + (p - (k + 1)) = p := by omega
        rw [h1', Nat.mod_self]
    rw [hmod]
    apply Nat.eq_of_testBit_eq; intro y
    rw [shiftMask, affMap, testBit_setBitsFrom]
    by_cases hy : y < p
    · simp only [hy, ↓reduceIte, Nat.one_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · simp only [hy, ↓reduceIte]
      cases hAy : A.testBit y with
      | false => rfl
      | true => exact absurd (hA y hAy) hy
  change shiftMask p t B ||| shiftMask p t (shiftMask p ((p - t % p) % p) A) = A ||| shiftMask p t B
  rw [h0, Nat.or_comm]

def pairWitVal (orbReps : List Nat) (μ : Nat → Int) : PairWit → Int
  | .ap3 _ _ _ => 0
  | .orb _ _ oid => μ (orbReps.getD oid 0)

private theorem evalPairWit_eq_mu {p : Nat} {invTab orbReps : List Nat} {D : Int} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ)
    (hinv : ∀ a b S, 1 ≤ a → a < p → μ (affMap p (invTab.getD a 0) b S) = μ S)
    {mask : Nat} {pw : PairWit}
    (hchk : checkPairWit p invTab orbReps mask pw = true) :
    μ mask = pairWitVal orbReps μ pw := by
  cases pw with
  | ap3 a b c =>
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, hap⟩, hma⟩, hmb⟩, hmc⟩ := hchk
    exact hμ.ap3_zero mask ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hap, hma, hmb, hmc⟩
  | orb a b oid =>
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨ha1, hap⟩, _⟩, _⟩, heq⟩ := hchk
    dsimp only [pairWitVal]
    rw [← heq, hinv a b mask ha1 hap]

private theorem shift_mu_inv {p : Nat} {invTab : List Nat}
    (hP : PrimeInvSpec p invTab) {μ : Nat → Int}
    (hinv : ∀ a b S, 1 ≤ a → a < p → μ (affMap p (invTab.getD a 0) b S) = μ S)
    (t S : Nat) : μ (shiftMask p t S) = μ S := by
  have hp := hP.p_ge
  have hinv1 : invTab.getD 1 0 = 1 := by
    have h0 := hP.inv_ok 1 (by omega) (by omega)
    rw [Nat.one_mul, Nat.mod_eq_of_lt h0.2.1] at h0
    exact h0.2.2
  unfold shiftMask
  rw [← hinv1]
  exact hinv 1 t S (by omega) (by omega)

private theorem tri_collapse (n : Nat) (F : Nat → Nat → Int)
    (hF : ∀ i < n, ∀ j < n, F j i = F i j) :
    sumList (List.range n) (fun i => sumList (List.range n) (fun j => F i j)) =
    sumList (List.range n) (fun i => sumList (List.range (n - i)) (fun dj =>
      (if i == i + dj then 1 else 2) * F i (i + dj))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hFk : ∀ i < k, ∀ j < k, F j i = F i j := fun i hi j hj => hF i (by omega) j (by omega)
    have hlhs : sumList (List.range (k + 1)) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) =
        sumList (List.range k) (fun i => sumList (List.range k) (fun j => F i j)) +
        sumList (List.range k) (fun i => 2 * F i k) + F k k := by
      have hout : sumList (List.range (k + 1)) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) =
          sumList (List.range k) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) +
          sumList (List.range (k + 1)) (fun j => F k j) := by
        let G : Nat → Int := fun i => sumList (List.range (k + 1)) (fun j => F i j)
        change sumList (List.range (k + 1)) G = sumList (List.range k) G + G k
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      rw [hout]
      have h1 : sumList (List.range k) (fun i => sumList (List.range (k + 1)) (fun j => F i j)) =
          sumList (List.range k) (fun i => sumList (List.range k) (fun j => F i j)) +
          sumList (List.range k) (fun i => F i k) := by
        rw [← sumList_add]
        apply sumList_congr; intro i _
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      have h2 : sumList (List.range (k + 1)) (fun j => F k j) =
          sumList (List.range k) (fun i => F i k) + F k k := by
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
        congr 1; apply sumList_congr; intro i hi
        exact hF i (by have := List.mem_range.mp hi; omega) k (by omega)
      have h3 : sumList (List.range k) (fun i => 2 * F i k) =
          sumList (List.range k) (fun i => F i k) + sumList (List.range k) (fun i => F i k) := by
        rw [← sumList_add]; apply sumList_congr; intro i _; omega
      rw [h1, h2, h3]; omega
    have hrhs : sumList (List.range (k + 1)) (fun i => sumList (List.range (k + 1 - i)) (fun dj =>
          (if i == i + dj then 1 else 2) * F i (i + dj))) =
        sumList (List.range k) (fun i => sumList (List.range (k - i)) (fun dj =>
          (if i == i + dj then 1 else 2) * F i (i + dj))) +
        sumList (List.range k) (fun i => 2 * F i k) + F k k := by
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
      have hlast : sumList (List.range (k + 1 - k)) (fun dj => (if k == k + dj then 1 else 2) * F k (k + dj)) = F k k := by
        have : k + 1 - k = 1 := by omega
        rw [this]; simp [sumList]
      rw [hlast]
      have hbody : sumList (List.range k) (fun i => sumList (List.range (k + 1 - i)) (fun dj =>
            (if i == i + dj then 1 else 2) * F i (i + dj))) =
          sumList (List.range k) (fun i => sumList (List.range (k - i)) (fun dj =>
            (if i == i + dj then 1 else 2) * F i (i + dj))) +
          sumList (List.range k) (fun i => 2 * F i k) := by
        rw [← sumList_add]
        apply sumList_congr; intro i hi
        have hi' : i < k := List.mem_range.mp hi
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub, List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
        have hadd : i + (k - i) = k := by omega
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        rw [hadd, hne]; simp
      rw [hbody]
    rw [hlhs, hrhs, ih hFk]

private theorem evalB0Direct_nonneg (c : DualCert) (D : Int) (μ : Nat → Int)
    (hP : PrimeInvSpec c.p c.invTab)
    (hμ : CyclicLasserrePos c.p 3 D μ)
    (hinv : ∀ a b S, 1 ≤ a → a < c.p → μ (affMap c.p (c.invTab.getD a 0) b S) = μ S)
    (horb0 : c.orbReps.getD 0 0 = 0)
    (hreps : ∀ r ∈ c.reps, isSubP c.p r ∧ popcountP c.p r ≤ 3)
    (hrepW : ∀ j < c.reps.length, μ (c.reps.getD j 0) = μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0))
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i, ∀ t < c.p,
      μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0)) =
        match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => μ (c.orbReps.getD oid 0))
    (v0 : Int) (u : List Int) :
    0 ≤ evalB0Direct c v0 u (fun k => μ (c.orbReps.getD k 0)) := by
  have hp0 : 0 < c.p := by have := hP.p_ge; omega
  have hp2 : 2 ≤ c.p := by have := hP.p_ge; omega
  have h1inv : (1 * 1) % c.p = 1 := Nat.mod_eq_of_lt (by omega)
  let m := c.reps.length
  let tail := (List.range m).flatMap (fun j => (List.range c.p).map (fun t => (u.getD j 0, shiftMask c.p t (c.reps.getD j 0))))
  let poly : List (Int × Nat) := (v0, 0) :: tail
  have hpoly_ok : ∀ ct ∈ poly, isSubP c.p ct.2 ∧ popcountP c.p ct.2 ≤ 3 := by
    intro ct hct
    rcases List.mem_cons.mp hct with rfl | hrest
    · refine ⟨fun i hi => by simp at hi, ?_⟩
      have h0 : popcountP c.p 0 = 0 := by unfold popcountP; simp
      show popcountP c.p 0 ≤ 3
      rw [h0]; omega
    · rw [List.mem_flatMap] at hrest
      obtain ⟨j, hj, hmap⟩ := hrest
      rw [List.mem_map] at hmap
      obtain ⟨t, _, rfl⟩ := hmap
      have hj' : j < m := List.mem_range.mp hj
      have hrm : c.reps.getD j 0 ∈ c.reps := getD_mem c.reps j 0 hj'
      refine ⟨isSubP_affMap _ _ _ _, ?_⟩
      rw [shiftMask, popcountP_affMap hp0 h1inv]
      exact (hreps _ hrm).2
  have hsos := hμ.sos poly hpoly_ok
  have hexp : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
      evalB0Direct c v0 u (fun k => μ (c.orbReps.getD k 0)) := by
    have hsplit : sumList ((v0, 0) :: tail) (fun ct1 => sumList ((v0, 0) :: tail) (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        v0 * v0 * μ 0 + 2 * v0 * sumList tail (fun ct => ct.1 * μ ct.2) +
        sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
      simp only [sumList_cons, Nat.zero_or, Nat.or_zero]
      have h1 : sumList tail (fun ct2 => v0 * ct2.1 * μ ct2.2) = v0 * sumList tail (fun ct => ct.1 * μ ct.2) := by
        rw [← sumList_mul_left]; apply sumList_congr; intro ct _; simp [Int.mul_assoc]
      have h2 : sumList tail (fun ct1 => ct1.1 * v0 * μ ct1.2 + sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
          v0 * sumList tail (fun ct => ct.1 * μ ct.2) + sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
        rw [sumList_add]; congr 1
        rw [← sumList_mul_left]; apply sumList_congr; intro ct _
        rw [Int.mul_comm ct.1 v0, Int.mul_assoc]
      have h2v : 2 * v0 * sumList tail (fun ct => ct.1 * μ ct.2) =
          v0 * sumList tail (fun ct => ct.1 * μ ct.2) + v0 * sumList tail (fun ct => ct.1 * μ ct.2) := by
        rw [Int.two_mul, Int.add_mul]
      rw [h1, h2, h2v]; omega
    have hlin : 2 * v0 * sumList tail (fun ct => ct.1 * μ ct.2) =
        sumList (List.range m) (fun j => 2 * (c.p : Int) * v0 * u.getD j 0 * μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0)) := by
      rw [sumList_flatMap, ← sumList_mul_left]
      apply sumList_congr; intro j hj
      have hj' : j < m := List.mem_range.mp hj
      rw [sumList_map]
      have hc : ∀ t ∈ List.range c.p, u.getD j 0 * μ (shiftMask c.p t (c.reps.getD j 0)) =
          u.getD j 0 * μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0) := by
        intro t _; rw [shift_mu_inv hP hinv, hrepW j hj']
      rw [sumList_congr hc, sumList_const, List.length_range]
      simp [Int.mul_assoc, Int.mul_left_comm]
    have hquad_pair : ∀ i < m, ∀ j < m,
        sumList (List.range c.p) (fun t1 => sumList (List.range c.p) (fun t2 =>
          u.getD i 0 * u.getD j 0 * μ (shiftMask c.p t1 (c.reps.getD i 0) ||| shiftMask c.p t2 (c.reps.getD j 0)))) =
        (c.p : Int) * u.getD i 0 * u.getD j 0 * sumList (List.range c.p) (fun t =>
          μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
      intro i hi j hj
      have hinner : ∀ t1 ∈ List.range c.p,
          sumList (List.range c.p) (fun t2 =>
            u.getD i 0 * u.getD j 0 * μ (shiftMask c.p t1 (c.reps.getD i 0) ||| shiftMask c.p t2 (c.reps.getD j 0))) =
          u.getD i 0 * u.getD j 0 * sumList (List.range c.p) (fun t =>
            μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
        intro t1 _
        rw [sumList_mul_left]
        apply congrArg (u.getD i 0 * u.getD j 0 * ·)
        have hbij := sumList_range_bij c.p
          (fun t => (t1 + t) % c.p) (fun t2 => (t2 + c.p - t1 % c.p) % c.p)
          (fun t2 => μ (shiftMask c.p t1 (c.reps.getD i 0) ||| shiftMask c.p t2 (c.reps.getD j 0)))
          (by intro t ht; refine ⟨Nat.mod_lt _ hp0, ?_⟩
              have h0 := mod_aff_left_inv hp0 h1inv ht (b := t1); simpa [Nat.one_mul, Nat.add_comm] using h0)
          (by intro t2 ht2; refine ⟨Nat.mod_lt _ hp0, ?_⟩
              have h0 := mod_aff_right_inv hp0 h1inv ht2 (b := t1); simpa [Nat.one_mul, Nat.add_comm] using h0)
        rw [← hbij]
        apply sumList_congr; intro t _
        rw [← shiftMask_shiftMask hp2 t1 t (c.reps.getD j 0)]
        change μ (affMap c.p 1 t1 (c.reps.getD i 0) ||| affMap c.p 1 t1 (shiftMask c.p t (c.reps.getD j 0))) = _
        rw [← affMap_or]
        exact shift_mu_inv hP hinv t1 _
      rw [sumList_congr hinner, sumList_const, List.length_range]
      simp [Int.mul_assoc]
    have hsymm : ∀ i < m, ∀ j < m,
        sumList (List.range c.p) (fun t => μ (c.reps.getD j 0 ||| shiftMask c.p t (c.reps.getD i 0))) =
        sumList (List.range c.p) (fun t => μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
      intro i hi j hj
      have hiS : isSubP c.p (c.reps.getD i 0) := (hreps _ (getD_mem c.reps i 0 hi)).1
      have hbij := sumList_range_bij c.p
        (fun t => (c.p - t % c.p) % c.p) (fun t => (c.p - t % c.p) % c.p)
        (fun t => μ (c.reps.getD j 0 ||| shiftMask c.p t (c.reps.getD i 0)))
        (by intro t ht; refine ⟨Nat.mod_lt _ hp0, ?_⟩
            rw [Nat.mod_eq_of_lt ht]
            cases t with
            | zero => simp [Nat.mod_self]
            | succ k =>
              have h1 : c.p - (k + 1) < c.p := by omega
              rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1]
              have h2 : c.p - (c.p - (k + 1)) = k + 1 := by omega
              rw [h2, Nat.mod_eq_of_lt ht])
        (by intro t ht; refine ⟨Nat.mod_lt _ hp0, ?_⟩
            rw [Nat.mod_eq_of_lt ht]
            cases t with
            | zero => simp [Nat.mod_self]
            | succ k =>
              have h1 : c.p - (k + 1) < c.p := by omega
              rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1]
              have h2 : c.p - (c.p - (k + 1)) = k + 1 := by omega
              rw [h2, Nat.mod_eq_of_lt ht])
      rw [← hbij]
      apply sumList_congr; intro t _
      rw [← shift_mu_inv hP hinv t, shift_symm hp2 t _ _ hiS]
    have hquad : sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        sumList (List.range m) (fun i => sumList (List.range (m - i)) (fun dj =>
          let j := i + dj
          let mult : Int := (c.p : Int) * u.getD i 0 * u.getD j 0 * (if i == j then 1 else 2)
          let pw_ij := (c.pairWits.getD i []).getD dj []
          sumList (List.range c.p) (fun t =>
            match pw_ij.getD t (.ap3 0 0 0) with
            | .ap3 _ _ _ => 0
            | .orb _ _ oid => mult * μ (c.orbReps.getD oid 0)))) := by
      have h1 : sumList tail (fun ct1 => sumList tail (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
          sumList (List.range m) (fun i => sumList (List.range m) (fun j =>
            (c.p : Int) * u.getD i 0 * u.getD j 0 * sumList (List.range c.p) (fun t =>
              μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))))) := by
        rw [sumList_flatMap]
        apply sumList_congr; intro i hi
        have hi' : i < m := List.mem_range.mp hi
        rw [sumList_map]
        have h2 : ∀ t1 ∈ List.range c.p,
            sumList tail (fun ct2 => u.getD i 0 * ct2.1 * μ (shiftMask c.p t1 (c.reps.getD i 0) ||| ct2.2)) =
            sumList (List.range m) (fun j => sumList (List.range c.p) (fun t2 =>
              u.getD i 0 * u.getD j 0 * μ (shiftMask c.p t1 (c.reps.getD i 0) ||| shiftMask c.p t2 (c.reps.getD j 0)))) := by
          intro t1 _
          rw [sumList_flatMap]
          apply sumList_congr; intro j _
          rw [sumList_map]
        rw [sumList_congr h2, sumList_swap]
        apply sumList_congr; intro j hj
        exact hquad_pair i hi' j (List.mem_range.mp hj)
      rw [h1, tri_collapse m _ (by
        intro i hi j hj
        rw [hsymm i hi j hj]
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])]
      apply sumList_congr; intro i hi
      have hi' : i < m := List.mem_range.mp hi
      apply sumList_congr; intro dj hdj
      have hdj' : dj < m - i := List.mem_range.mp hdj
      rw [← Int.mul_assoc, ← sumList_mul_left]
      apply sumList_congr; intro t ht
      have ht' : t < c.p := List.mem_range.mp ht
      rw [hpw i hi' dj hdj' t ht']
      cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
      | ap3 _ _ _ => simp
      | orb _ _ oid => simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hsplit, hlin, hquad]
    unfold evalB0Direct
    dsimp only
    rw [horb0]
  rw [← hexp]
  exact hsos

private theorem evalB1Direct_nonneg (c : DualCert) (D : Int) (μ : Nat → Int)
    (hP : PrimeInvSpec c.p c.invTab)
    (hμ : CyclicLasserrePos c.p 3 D μ)
    (hinv : ∀ a b S, 1 ≤ a → a < c.p → μ (affMap c.p (c.invTab.getD a 0) b S) = μ S)
    (hreps : ∀ r ∈ c.reps, isSubP c.p r ∧ popcountP c.p r ≤ 3)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i, ∀ t < c.p,
      μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0)) =
        match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => μ (c.orbReps.getD oid 0))
    (av bv : List Int) :
    0 ≤ evalB1Direct c (autoCorr c.p c.cosTab c.cosTab) (autoCorr c.p c.cosTab c.sinTab)
          (autoCorr c.p c.sinTab c.cosTab) (autoCorr c.p c.sinTab c.sinTab)
          av bv (fun k => μ (c.orbReps.getD k 0)) := by
  have hp0 : 0 < c.p := by have := hP.p_ge; omega
  have hp2 : 2 ≤ c.p := by have := hP.p_ge; omega
  have h1inv : (1 * 1) % c.p = 1 := Nat.mod_eq_of_lt (by omega)
  let m := c.reps.length
  let fVal : Nat → Nat → Int := fun j m0 =>
    av.getD j 0 * c.cosTab.getD m0 0 + bv.getD j 0 * c.sinTab.getD m0 0
  let poly : List (Int × Nat) :=
    (List.range m).flatMap (fun j => (List.range c.p).map (fun m0 => (fVal j m0, shiftMask c.p m0 (c.reps.getD j 0))))
  have hpoly_ok : ∀ ct ∈ poly, isSubP c.p ct.2 ∧ popcountP c.p ct.2 ≤ 3 := by
    intro ct hct
    rw [List.mem_flatMap] at hct
    obtain ⟨j, hj, hmap⟩ := hct
    rw [List.mem_map] at hmap
    obtain ⟨m0, _, rfl⟩ := hmap
    have hj' : j < m := List.mem_range.mp hj
    have hrm : c.reps.getD j 0 ∈ c.reps := getD_mem c.reps j 0 hj'
    refine ⟨isSubP_affMap _ _ _ _, ?_⟩
    rw [shiftMask, popcountP_affMap hp0 h1inv]
    exact (hreps _ hrm).2
  have hsos := hμ.sos poly hpoly_ok
  have hac : ∀ (f g : List Int) (t : Nat), t < c.p →
      (autoCorr c.p f g).getD t 0 = sumList (List.range c.p) (fun k => f.getD k 0 * g.getD ((k + t) % c.p) 0) := by
    intro f g t ht
    unfold autoCorr
    rw [list_getD_eq_getElem _ _ _ (by simp [ht])]
    simp
  have hpair : ∀ i < m, ∀ j < m,
      sumList (List.range c.p) (fun m0 => sumList (List.range c.p) (fun m1 =>
        fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))) =
      sumList (List.range c.p) (fun t =>
        (sumList (List.range c.p) (fun m0 => fVal i m0 * fVal j ((m0 + t) % c.p))) *
        μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
    intro i hi j hj
    have h1 : ∀ m0 ∈ List.range c.p,
        sumList (List.range c.p) (fun m1 =>
          fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0))) =
        sumList (List.range c.p) (fun t =>
          fVal i m0 * fVal j ((m0 + t) % c.p) * μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))) := by
      intro m0 _
      have hbij := sumList_range_bij c.p
        (fun t => (m0 + t) % c.p) (fun m1 => (m1 + c.p - m0 % c.p) % c.p)
        (fun m1 => fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))
        (by intro t ht; refine ⟨Nat.mod_lt _ hp0, ?_⟩
            have h0 := mod_aff_left_inv hp0 h1inv ht (b := m0); simpa [Nat.one_mul, Nat.add_comm] using h0)
        (by intro m1 hm1; refine ⟨Nat.mod_lt _ hp0, ?_⟩
            have h0 := mod_aff_right_inv hp0 h1inv hm1 (b := m0); simpa [Nat.one_mul, Nat.add_comm] using h0)
      rw [← hbij]
      apply sumList_congr; intro t _
      rw [← shiftMask_shiftMask hp2 m0 t (c.reps.getD j 0)]
      change fVal i m0 * fVal j ((m0 + t) % c.p) * μ (affMap c.p 1 m0 (c.reps.getD i 0) ||| affMap c.p 1 m0 (shiftMask c.p t (c.reps.getD j 0))) = _
      rw [← affMap_or]
      congr 1
      exact shift_mu_inv hP hinv m0 _
    rw [sumList_congr h1, sumList_swap]
    apply sumList_congr; intro t _
    rw [← sumList_mul_right]
  let F : Nat → Nat → Int := fun i j =>
    sumList (List.range c.p) (fun m0 => sumList (List.range c.p) (fun m1 =>
      fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0))))
  have hFsymm : ∀ i < m, ∀ j < m, F j i = F i j := by
    intro i _ j _
    dsimp only [F]
    rw [sumList_swap]
    apply sumList_congr; intro m0 _
    apply sumList_congr; intro m1 _
    rw [Nat.or_comm, Int.mul_comm (fVal j m1) (fVal i m0)]
  have hcorr : ∀ i j t, t < c.p →
      sumList (List.range c.p) (fun m0 => fVal i m0 * fVal j ((m0 + t) % c.p)) =
      av.getD i 0 * av.getD j 0 * (autoCorr c.p c.cosTab c.cosTab).getD t 0 +
      av.getD i 0 * bv.getD j 0 * (autoCorr c.p c.cosTab c.sinTab).getD t 0 +
      bv.getD i 0 * av.getD j 0 * (autoCorr c.p c.sinTab c.cosTab).getD t 0 +
      bv.getD i 0 * bv.getD j 0 * (autoCorr c.p c.sinTab c.sinTab).getD t 0 := by
    intro i j t ht
    rw [hac c.cosTab c.cosTab t ht, hac c.cosTab c.sinTab t ht,
        hac c.sinTab c.cosTab t ht, hac c.sinTab c.sinTab t ht,
        ← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left,
        ← sumList_add, ← sumList_add, ← sumList_add]
    apply sumList_congr; intro m0 _
    dsimp only [fVal]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
    omega
  have hexp : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
      evalB1Direct c (autoCorr c.p c.cosTab c.cosTab) (autoCorr c.p c.cosTab c.sinTab)
        (autoCorr c.p c.sinTab c.cosTab) (autoCorr c.p c.sinTab c.sinTab)
        av bv (fun k => μ (c.orbReps.getD k 0)) := by
    have h1 : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        sumList (List.range m) (fun i => sumList (List.range m) (fun j => F i j)) := by
      rw [sumList_flatMap]
      apply sumList_congr; intro i _
      rw [sumList_map]
      have h2 : ∀ m0 ∈ List.range c.p,
          sumList poly (fun ct2 => fVal i m0 * ct2.1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| ct2.2)) =
          sumList (List.range m) (fun j => sumList (List.range c.p) (fun m1 =>
            fVal i m0 * fVal j m1 * μ (shiftMask c.p m0 (c.reps.getD i 0) ||| shiftMask c.p m1 (c.reps.getD j 0)))) := by
        intro m0 _
        rw [sumList_flatMap]
        apply sumList_congr; intro j _
        rw [sumList_map]
      rw [sumList_congr h2, sumList_swap]
    rw [h1, tri_collapse m F hFsymm]
    unfold evalB1Direct
    apply sumList_congr; intro i hi
    have hi' : i < m := List.mem_range.mp hi
    apply sumList_congr; intro dj hdj
    have hdj' : dj < m - i := List.mem_range.mp hdj
    dsimp only [F]
    rw [hpair i hi' (i + dj) (by omega), ← sumList_mul_left]
    apply sumList_congr; intro t ht
    have ht' : t < c.p := List.mem_range.mp ht
    rw [hcorr i (i + dj) t ht', hpw i hi' dj hdj' t ht']
    cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
    | ap3 _ _ _ => simp
    | orb _ _ oid => simp [Int.mul_assoc]
  rw [← hexp]
  exact hsos

theorem checkDualCert_sound (c : DualCert) (num ubDen : Int) (hchk : checkDualCert c num ubDen = true) :
    ∀ (D0 : Int) (μ0 : Nat → Int), CyclicLasserrePos c.p 3 D0 μ0 →
      ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x)) ≤ num * D0 := by
  unfold checkDualCert at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP_b, hnO_b⟩, hn1024_b⟩, ho0_b⟩, ho1_b⟩, hreps_b⟩, horbs_b⟩, _⟩, _⟩, _⟩, _⟩,
          hrepW_b⟩, hpw_b⟩, hterms_b⟩, hfin_b⟩ := hchk
  have hP : PrimeInvSpec c.p c.invTab := checkPrimeInv_sound c.p c.invTab hP_b
  have hnO : 2 ≤ c.orbReps.length := of_decide_eq_true hnO_b
  have hn1024 : c.orbReps.length ≤ 1024 := of_decide_eq_true hn1024_b
  have ho0 : c.orbReps.getD 0 0 = 0 := by
    have h0 := beq_iff_eq.mp ho0_b
    rw [list_getD_eq_getElem _ _ _ (by omega)] at h0 ⊢
    exact h0
  have ho1 : c.orbReps.getD 1 0 = 1 := by
    have h1 := beq_iff_eq.mp ho1_b
    rw [list_getD_eq_getElem _ _ _ (by omega)] at h1 ⊢
    exact h1
  have hreps : ∀ r ∈ c.reps, isSubP c.p r ∧ popcountP c.p r ≤ 3 := by
    intro r hr
    have h := (List.all_eq_true.mp hreps_b) r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isSubP_of_isSubPB h.1, h.2⟩
  have horbs : ∀ o ∈ c.orbReps, isSubP c.p o ∧ popcountP c.p o ≤ 6 := by
    intro o ho
    have h := (List.all_eq_true.mp horbs_b) o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isSubP_of_isSubPB h.1, h.2⟩
  simp only [decide_eq_true_eq] at hfin_b
  obtain ⟨⟨hubPos, hBpos⟩, hineq⟩ := hfin_b
  intro D0 μ0 hμ0
  let D := ((c.p - 1) * c.p : Nat) * D0
  let μ := aglAvg c.p c.invTab μ0
  have hμ : CyclicLasserrePos c.p 3 D μ := aglAvg_feasible hP hμ0
  have hinv : ∀ a b S, 1 ≤ a → a < c.p → μ (affMap c.p (c.invTab.getD a 0) b S) = μ S :=
    fun a b S ha1 hap => aglAvg_inv hP μ0 a b S ha1 hap
  let y : Nat → Int := fun k => μ (c.orbReps.getD k 0)
  have hrepOid : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length := by
    intro j hj
    have h := (List.all_eq_true.mp hrepW_b) j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hjL : j < c.repWits.length := by
      by_cases hlt : j < c.repWits.length
      · exact hlt
      · exfalso
        have ha := h.1.1.1.1
        rw [list_getD_eq_default _ _ _ (by omega)] at ha
        omega
    have heqD : c.repWits.getD j (1, 0, 0) = c.repWits.getD j (0, 0, c.orbReps.length) := by
      rw [list_getD_eq_getElem _ _ _ hjL, list_getD_eq_getElem _ _ _ hjL]
    rw [heqD]; exact h.1.2
  have hrepW : ∀ j < c.reps.length, μ (c.reps.getD j 0) = μ (c.orbReps.getD (c.repWits.getD j (1, 0, 0)).2.2 0) := by
    intro j hj
    have h := (List.all_eq_true.mp hrepW_b) j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hjL : j < c.repWits.length := by
      by_cases hlt : j < c.repWits.length
      · exact hlt
      · exfalso
        have ha := h.1.1.1.1
        rw [list_getD_eq_default _ _ _ (by omega)] at ha
        omega
    have heqD : c.repWits.getD j (1, 0, 0) = c.repWits.getD j (0, 0, c.orbReps.length) := by
      rw [list_getD_eq_getElem _ _ _ hjL, list_getD_eq_getElem _ _ _ hjL]
    have htr := ITrie2.get_ofNatList c.orbReps (c.repWits.getD j (0, 0, c.orbReps.length)).2.2 hn1024 h.1.2
    have h2 : (affMap c.p (c.invTab.getD (c.repWits.getD j (0, 0, c.orbReps.length)).1 0) (c.repWits.getD j (0, 0, c.orbReps.length)).2.1 (c.reps.getD j 0) : Int) =
        (c.orbReps.getD (c.repWits.getD j (0, 0, c.orbReps.length)).2.2 0 : Int) := by
      rw [← htr]; exact h.2
    have h2N := Int.ofNat.inj h2
    rw [heqD, ← h2N, hinv _ _ _ h.1.1.1.1 h.1.1.1.2]
  have hpw_meta : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      (∀ t < c.p, checkPairWit c.p c.invTab c.orbReps
        (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0))
        (((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0)) = true) := by
    intro i hi dj hdj
    have h1 := (List.all_eq_true.mp hpw_b) i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 dj (List.mem_range.mpr hdj)
    simp only [decide_eq_true_eq, beq_iff_eq] at h2
    exact ⟨h2.1, fun t ht => checkPairWit_of_fast c.p c.invTab c.orbReps hn1024 _ _ (h2.2 t (List.mem_range.mpr ht))⟩
  have hpw_oid : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length := by
    intro i hi dj hdj
    obtain ⟨hlen, hchk_t⟩ := hpw_meta i hi dj hdj
    refine ⟨hlen, ?_⟩
    intro pw hmem
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    have hchk := hchk_t t (by omega)
    have hget : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) = ((c.pairWits.getD i []).getD dj [])[t] :=
      list_getD_eq_getElem _ _ _ ht
    rw [hget] at hchk
    cases hpw_at : ((c.pairWits.getD i []).getD dj [])[t] with
    | ap3 _ _ _ => trivial
    | orb a b oid =>
      rw [hpw_at] at hchk
      simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk.1.2
  have hpw_mu : ∀ i < c.reps.length, ∀ dj < c.reps.length - i, ∀ t < c.p,
      μ (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD (i + dj) 0)) =
        match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
        | .ap3 _ _ _ => 0
        | .orb _ _ oid => μ (c.orbReps.getD oid 0) := by
    intro i hi dj hdj t ht
    have h := evalPairWit_eq_mu hμ hinv ((hpw_meta i hi dj hdj).2 t ht)
    cases hpw_at : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
    | ap3 a b c' => rw [hpw_at] at h; exact h
    | orb a b oid => rw [hpw_at] at h; exact h
  let rcc := autoCorr c.p c.cosTab c.cosTab
  let rcs := autoCorr c.p c.cosTab c.sinTab
  let rsc := autoCorr c.p c.sinTab c.cosTab
  let rss := autoCorr c.p c.sinTab c.sinTab
  let stepFn := fun (acc : ITrie2) (t : SOSTerm) =>
    match t with
    | .b0 w v0 u => addRowB0 c w v0 u acc
    | .b1 w av bv => addRowB1 c rcc rcs rsc rss w av bv acc
  have hfold_nonneg : ∀ (ts : List SOSTerm) (acc : ITrie2),
      0 ≤ sumList (List.range c.orbReps.length) (fun k => acc.get k * y k) →
      (∀ t ∈ ts, match t with | .b0 w _ _ => 0 ≤ w | .b1 w _ _ => 0 ≤ w) →
      0 ≤ sumList (List.range c.orbReps.length) (fun k => (ts.foldl stepFn acc).get k * y k) := by
    intro ts
    induction ts with
    | nil => intro acc hnn _; exact hnn
    | cons t ts ih =>
      intro acc hnn hts
      have hw := hts t (List.mem_cons_self ..)
      have hts' := fun t' ht' => hts t' (List.mem_cons_of_mem t ht')
      cases t with
      | b0 w v0 u =>
        have hdot1 := dot_addRowB0 c w v0 u y hrepOid hpw_oid hnO hn1024 acc
        have hpos := evalB0Direct_nonneg c D μ hP hμ hinv ho0 hreps hrepW hpw_mu v0 u
        have hwpos : 0 ≤ w * evalB0Direct c v0 u y := Int.mul_nonneg hw hpos
        exact ih _ (by dsimp only [stepFn]; rw [hdot1]; omega) hts'
      | b1 w av bv =>
        have hdot1 := dot_addRowB1 c rcc rcs rsc rss w av bv y hpw_oid hn1024 acc
        have hpos := evalB1Direct_nonneg c D μ hP hμ hinv hreps hpw_mu av bv
        have hwpos : 0 ≤ w * evalB1Direct c rcc rcs rsc rss av bv y := Int.mul_nonneg hw hpos
        exact ih _ (by dsimp only [stepFn]; rw [hdot1]; omega) hts'
  have hinit_nn : 0 ≤ sumList (List.range c.orbReps.length) (fun k => ITrie2.empty.get k * y k) := by
    have h0 : ∀ k ∈ List.range c.orbReps.length, ITrie2.empty.get k * y k = 0 := by
      intro k _; simp [ITrie2.get_empty]
    rw [sumList_congr h0, sumList_zero]; exact Int.le_refl 0
  have hterms_ok : ∀ t ∈ c.terms, match t with | .b0 w _ _ => 0 ≤ w | .b1 w _ _ => 0 ≤ w := by
    intro t ht
    have h := (List.all_eq_true.mp hterms_b) t ht
    cases t with
    | b0 w _ _ => exact of_decide_eq_true h
    | b1 w _ _ => exact of_decide_eq_true h
  let tot := c.terms.foldl stepFn ITrie2.empty
  have htot_nn : 0 ≤ sumList (List.range c.orbReps.length) (fun k => tot.get k * y k) :=
    hfold_nonneg c.terms ITrie2.empty hinit_nn hterms_ok
  have hsplit_tot : sumList (List.range c.orbReps.length) (fun k => tot.get k * y k) =
      tot.get 0 * y 0 + tot.get 1 * y 1 +
      sumList (List.range (c.orbReps.length - 2)) (fun k0 => tot.get (k0 + 2) * y (k0 + 2)) := by
    have hlen : c.orbReps.length = (c.orbReps.length - 2) + 2 := by omega
    have hshift : ∀ n (f : Nat → Int), sumList (List.range (n + 2)) f =
        f 0 + f 1 + sumList (List.range n) (fun k => f (k + 2)) := by
      intro n f
      have h1 : List.range (n + 2) = 0 :: 1 :: (List.range n).map (fun k => k + 2) := by
        rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rw [h1, sumList_cons, sumList_cons, sumList_map]; omega
    have h1 := hshift (c.orbReps.length - 2) (fun k => tot.get k * y k)
    rwa [← hlen] at h1
  rw [hsplit_tot] at htot_nn
  have htail_le : sumList (List.range (c.orbReps.length - 2)) (fun k0 => tot.get (k0 + 2) * y (k0 + 2)) ≤
      sumList (List.range (c.orbReps.length - 2)) (fun k0 =>
        (if 0 < tot.get (k0 + 2) then tot.get (k0 + 2) else 0) * D) := by
    apply sumList_le; intro k0 hk0
    have hk0' : k0 + 2 < c.orbReps.length := by have := List.mem_range.mp hk0; omega
    have hmemO : c.orbReps.getD (k0 + 2) 0 ∈ c.orbReps := getD_mem c.orbReps (k0 + 2) 0 hk0'
    have hbd := hμ.bounds _ (horbs _ hmemO).1 (horbs _ hmemO).2
    by_cases hpos : 0 < tot.get (k0 + 2)
    · simp only [hpos, ↓reduceIte]
      exact Int.mul_le_mul_of_nonneg_left hbd.2 (by omega)
    · simp only [hpos, ↓reduceIte, Int.zero_mul]
      have h1 : 0 ≤ (-tot.get (k0 + 2)) * y (k0 + 2) := Int.mul_nonneg (by omega) hbd.1
      rw [Int.neg_mul] at h1; omega
  rw [sumList_mul_right] at htail_le
  have hy0 : y 0 = D := by dsimp only [y]; rw [ho0, hμ.norm]
  have hy1 : y 1 = μ 1 := by dsimp only [y]; rw [ho1]
  let B := -tot.get 1
  let posSlack := sumList (List.range (c.orbReps.length - 2)) (fun k0 =>
    let v := tot.get (k0 + 2); if 0 < v then v else 0)
  let A := tot.get 0 + posSlack
  have hBy1 : B * μ 1 ≤ A * D := by
    dsimp only [B, A, posSlack]
    rw [hy0, hy1] at htot_nn
    rw [Int.neg_mul, Int.add_mul]
    omega
  have hpPos : (0 : Int) < (c.p : Int) := by have := hP.p_ge; omega
  have hstep1 : B * (ubDen * ((c.p : Int) * μ 1)) ≤ ((c.p : Int) * A * ubDen) * D := by
    have hmul := Int.mul_le_mul_of_nonneg_left hBy1 (Int.mul_nonneg (by omega) (by omega) : 0 ≤ (c.p : Int) * ubDen)
    have hl : (c.p : Int) * ubDen * (B * μ 1) = B * (ubDen * ((c.p : Int) * μ 1)) := by
      simp [Int.mul_assoc, Int.mul_comm]
    have hr : (c.p : Int) * ubDen * (A * D) = ((c.p : Int) * A * ubDen) * D := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [← hl, ← hr]; exact hmul
  have hstep2 : ((c.p : Int) * A * ubDen) * D ≤ (num * B) * D :=
    Int.mul_le_mul_of_nonneg_right hineq (by have := hμ.D_pos; omega)
  have hstep3 : B * (ubDen * ((c.p : Int) * μ 1)) ≤ B * (num * D) := by
    have hr : (num * B) * D = B * (num * D) := by
      rw [Int.mul_comm num B, Int.mul_assoc]
    rw [← hr]; exact Int.le_trans hstep1 hstep2
  have hcancelB : ubDen * ((c.p : Int) * μ 1) ≤ num * D := by
    by_cases hle : ubDen * ((c.p : Int) * μ 1) ≤ num * D
    · exact hle
    · exfalso
      have hlt : num * D < ubDen * ((c.p : Int) * μ 1) := by omega
      have hmul := Int.mul_lt_mul_of_pos_left hlt hBpos
      exact Int.not_lt.mpr hstep3 hmul
  rw [aglAvg_obj hP μ0] at hcancelB
  have hGpos : (0 : Int) < ((c.p - 1) * c.p : Nat) :=
    int_ofNat_pos (Nat.mul_pos (by have := hP.p_ge; omega) (by have := hP.p_ge; omega))
  have hfinal : (((c.p - 1) * c.p : Nat) : Int) * (ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x))) ≤
      (((c.p - 1) * c.p : Nat) : Int) * (num * D0) := by
    have hl : (((c.p - 1) * c.p : Nat) : Int) * (ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x))) =
        ubDen * ((((c.p - 1) * c.p : Nat) : Int) * sumList (List.range c.p) (fun x => μ0 (1 <<< x))) :=
      Int.mul_left_comm _ _ _
    have hr : (((c.p - 1) * c.p : Nat) : Int) * (num * D0) = num * D := by
      dsimp only [D]; simp [Int.mul_assoc, Int.mul_comm]
    rw [hl, hr]; exact hcancelB
  by_cases hle : ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x)) ≤ num * D0
  · exact hle
  · exfalso
    have hlt : num * D0 < ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x)) := by omega
    have hmul := Int.mul_lt_mul_of_pos_left hlt hGpos
    exact Int.not_lt.mpr hfinal hmul
'''


LEAN_SECTION_5 = r'''
/-! ## 5. Exact Zero-Float Full `92 × 92` Primal PSD Witness for `L_2^+(Z_13) ≥ 40859/10000` -/

inductive IntTree where
  | leaf
  | node (k : Nat) (v : Int) (l r : IntTree)

def lookupIntTree (t : IntTree) (x : Nat) : Int :=
  match t with
  | .leaf => 0
  | .node k v l r =>
      if x == k then v
      else if x < k then lookupIntTree l x
      else lookupIntTree r x

def has3APMod13B (S : Nat) : Bool :=
  (List.range 13).any (fun a =>
    S.testBit a &&
    (List.range 13).any (fun b =>
      (a != b) && S.testBit b &&
      (let c := (2 * b + 13 - a) % 13
       (c != a) && (c != b) && S.testBit c)))

theorem has3APMod13B_of_has3APMod {S : Nat} (h : has3APMod 13 S) : has3APMod13B S = true := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hap, hSa, hSb, hSc⟩ := h
  unfold has3APMod13B
  rw [List.any_eq_true]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  simp only [hSa, Bool.true_and, List.any_eq_true]
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  have hceq : (2 * b + 13 - a) % 13 = c := by omega
  simp [hab, hSb, hceq, Ne.symm hac, Ne.symm hbc, hSc]

def checkIntTree13 (D : Int) : IntTree → Bool
  | .leaf => true
  | .node k v l r =>
      decide (0 ≤ v) && decide (v ≤ D) && !has3APMod13B k &&
      checkIntTree13 D l && checkIntTree13 D r

theorem lookupIntTree_bounds {D : Int} (hD : 0 ≤ D) :
    ∀ (t : IntTree) (x : Nat), checkIntTree13 D t = true → 0 ≤ lookupIntTree t x ∧ lookupIntTree t x ≤ D
  | .leaf, _, _ => ⟨Int.le_refl 0, hD⟩
  | .node k v l r, x, h => by
    simp only [checkIntTree13, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupIntTree
    split
    · exact ⟨h.1.1.1.1, h.1.1.1.2⟩
    · split
      · exact lookupIntTree_bounds hD l x h.1.2
      · exact lookupIntTree_bounds hD r x h.2

theorem lookupIntTree_ap3_zero {D : Int} :
    ∀ (t : IntTree) (x : Nat), checkIntTree13 D t = true → has3APMod13B x = true → lookupIntTree t x = 0
  | .leaf, _, _, _ => rfl
  | .node k v l r, x, h, hap => by
    simp only [checkIntTree13, Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold lookupIntTree
    split
    · rename_i heq
      have hxk : x = k := beq_iff_eq.mp heq
      subst hxk; rw [hap] at h; exact False.elim (Bool.noConfusion h.1.1.2)
    · split
      · exact lookupIntTree_ap3_zero l x h.1.2 hap
      · exact lookupIntTree_ap3_zero r x h.2 hap

def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

def checkDiagDomPSD (S : Int) (basis : List Nat) (w : List Int) (qCols : List (List Int)) (μ : Nat → Int) : Bool :=
  let n := basis.length
  let S2 := S * S
  (List.range n).all (fun i =>
    let bi := basis.getD i 0
    let wi := w.getD i 0
    let qi := qCols.getD i []
    let rii := S2 * wi * wi * μ (bi ||| bi) - dotList qi qi
    let offSum := sumList (List.range n) (fun j =>
      if j == i then 0 else
        let bj := basis.getD j 0
        let wj := w.getD j 0
        let qj := qCols.getD j []
        let rij := S2 * wi * wj * μ (bi ||| bj) - dotList qi qj
        if rij < 0 then -rij else rij)
    decide (offSum ≤ rii))

private theorem dotList_symm : ∀ (a b : List Int), dotList a b = dotList b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [dotList, Int.mul_comm x y, dotList_symm xs ys]

private theorem dotList_eq_sum (K : Nat) (a b : List Int) (ha : a.length ≤ K) (hb : b.length ≤ K) :
    dotList a b = sumList (List.range K) (fun k => a.getD k 0 * b.getD k 0) := by
  induction K generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp at ha hb <;> rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, sumList_cons, sumList_map]
    cases a with
    | nil =>
      simp only [dotList, List.getD_nil, Int.zero_mul, Int.zero_add]
      exact (sumList_zero (List.range k)).symm
    | cons x xs =>
      cases b with
      | nil =>
        simp only [dotList, List.getD_nil, Int.mul_zero, Int.zero_add]
        exact (sumList_zero (List.range k)).symm
      | cons y ys =>
        simp only [dotList, List.getD_cons_zero, List.getD_cons_succ]
        simp only [List.length_cons] at ha hb
        rw [ih xs ys (by omega) (by omega)]

theorem checkDiagDomPSD_sound (S : Int) (basis : List Nat) (w : List Int) (qCols : List (List Int)) (μ : Nat → Int)
    (hS : 0 < S)
    (hqlen : ∀ i < basis.length, (qCols.getD i []).length ≤ basis.length)
    (hchk : checkDiagDomPSD S basis w qCols μ = true) :
    ∀ u : Nat → Int,
      0 ≤ sumList (List.range basis.length) (fun i =>
        sumList (List.range basis.length) (fun j =>
          u i * u j * (w.getD i 0 * w.getD j 0 * μ (basis.getD i 0 ||| basis.getD j 0)))) := by
  intro u
  let n := basis.length
  let S2 := S * S
  let R : Nat → Nat → Int := fun i j =>
    S2 * w.getD i 0 * w.getD j 0 * μ (basis.getD i 0 ||| basis.getD j 0) - dotList (qCols.getD i []) (qCols.getD j [])
  have hQ : sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * dotList (qCols.getD i []) (qCols.getD j []))) =
      sumList (List.range n) (fun k =>
        (sumList (List.range n) (fun i => u i * (qCols.getD i []).getD k 0)) *
        (sumList (List.range n) (fun j => u j * (qCols.getD j []).getD k 0))) := by
    have h1 : ∀ i ∈ List.range n,
        sumList (List.range n) (fun j => u i * u j * dotList (qCols.getD i []) (qCols.getD j [])) =
        sumList (List.range n) (fun k => sumList (List.range n) (fun j =>
          (u i * (qCols.getD i []).getD k 0) * (u j * (qCols.getD j []).getD k 0))) := by
      intro i hi
      have hi' : i < n := List.mem_range.mp hi
      have h2 : ∀ j ∈ List.range n,
          u i * u j * dotList (qCols.getD i []) (qCols.getD j []) =
          sumList (List.range n) (fun k => (u i * (qCols.getD i []).getD k 0) * (u j * (qCols.getD j []).getD k 0)) := by
        intro j hj
        rw [dotList_eq_sum n _ _ (hqlen i hi') (hqlen j (List.mem_range.mp hj)), ← sumList_mul_left]
        apply sumList_congr; intro k _; simp [Int.mul_assoc, Int.mul_left_comm]
      rw [sumList_congr h2, sumList_swap]
    rw [sumList_congr h1, sumList_swap]
    apply sumList_congr; intro k _
    have h3 : ∀ i ∈ List.range n,
        sumList (List.range n) (fun j => (u i * (qCols.getD i []).getD k 0) * (u j * (qCols.getD j []).getD k 0)) =
        (u i * (qCols.getD i []).getD k 0) * sumList (List.range n) (fun j => u j * (qCols.getD j []).getD k 0) :=
      fun i _ => sumList_mul_left _ _ _
    rw [sumList_congr h3, sumList_mul_right]
  have hQ_nn : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * dotList (qCols.getD i []) (qCols.getD j []))) := by
    rw [hQ]; apply sumList_nonneg; intro k _; exact int_mul_self_nonneg _
  have hRsymm : ∀ i j, R i j = R j i := by
    intro i j; dsimp only [R]
    rw [Nat.or_comm, dotList_symm]
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR_nn : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
    let absR : Nat → Nat → Int := fun i j => if R i j < 0 then -R i j else R i j
    let sgnR : Nat → Nat → Int := fun i j => if R i j < 0 then -1 else 1
    have hterm : ∀ i j, 0 ≤ absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)) := by
      intro i j
      apply Int.mul_nonneg
      · dsimp only [absR]; split <;> omega
      · exact int_mul_self_nonneg _
    have hpair_id : ∀ i j,
        absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)) =
        absR i j * (u i * u i) + absR i j * (u j * u j) + 2 * (u i * u j * R i j) := by
      intro i j
      dsimp only [absR, sgnR]
      split
      · simp only [Int.neg_mul, Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_neg]
        have h1 : R i j * (u i * u j) = u i * u j * R i j := Int.mul_comm _ _
        have h2 : R i j * (u j * u i) = u i * u j * R i j := by rw [Int.mul_comm (u j) (u i), Int.mul_comm]
        omega
      · simp only [Int.one_mul, Int.mul_add, Int.add_mul]
        have h1 : R i j * (u i * u j) = u i * u j * R i j := Int.mul_comm _ _
        have h2 : R i j * (u j * u i) = u i * u j * R i j := by rw [Int.mul_comm (u j) (u i), Int.mul_comm]
        omega
    have hsum_sq : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        if j == i then 0 else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)))) := by
      apply sumList_nonneg; intro i _; apply sumList_nonneg; intro j _
      split
      · exact Int.le_refl 0
      · exact hterm i j
    have hdiag_nn : 0 ≤ sumList (List.range n) (fun i =>
        2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i))) := by
      unfold checkDiagDomPSD at hchk
      rw [List.all_eq_true] at hchk
      apply sumList_nonneg; intro i hi
      have hd := of_decide_eq_true (hchk i hi)
      have hsq : 0 ≤ u i * u i := int_mul_self_nonneg _
      have hdiff : 0 ≤ R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j) := by
        dsimp only [R, absR, S2, n] at hd ⊢
        omega
      have h1 : 0 ≤ (R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i) :=
        Int.mul_nonneg hdiff hsq
      omega
    have h2id :
        sumList (List.range n) (fun i =>
          2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i))) +
        sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
          if j == i then 0 else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)))) =
        2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
      have hexp1 : sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
            if j == i then 0 else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j)))) =
          sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) +
          sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u j * u j))) +
          2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j)) := by
        have hA : ∀ i j, (if j == i then (0 : Int) else absR i j * ((u i + sgnR i j * u j) * (u i + sgnR i j * u j))) =
            (if j == i then 0 else absR i j * (u i * u i)) +
            (if j == i then 0 else absR i j * (u j * u j)) +
            (if j == i then 0 else 2 * (u i * u j * R i j)) := by
          intro i j
          split
          · omega
          · exact hpair_id i j
        have hB : ∀ i, sumList (List.range n) (fun j => if j == i then 0 else 2 * (u i * u j * R i j)) =
            2 * sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j) := by
          intro i; rw [← sumList_mul_left]; apply sumList_congr; intro j _; split <;> omega
        simp only [hA, sumList_add, hB, sumList_mul_left]
      have hsym_abs : sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u j * u j))) =
          sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) := by
        rw [sumList_swap]
        apply sumList_congr; intro j _
        apply sumList_congr; intro i _
        have heq_b : (j == i) = (i == j) := by
          by_cases h : j = i
          · subst h; simp
          · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
        have habs_s : absR i j = absR j i := by dsimp only [absR]; rw [hRsymm i j]
        rw [heq_b, habs_s]
      have hcomb : ∀ i,
          2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i)) +
          2 * sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i)) =
          2 * (u i * u i * R i i) := by
        intro i
        have hfac : sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i)) =
            (sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i) := by
          rw [← sumList_mul_right]; apply sumList_congr; intro j _; split <;> simp
        rw [hfac, Int.sub_mul]
        have hcm : R i i * (u i * u i) = u i * u i * R i i := Int.mul_comm _ _
        omega
      have hdiag_off : ∀ i ∈ List.range n,
          u i * u i * R i i + sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j) =
          sumList (List.range n) (fun j => u i * u j * R i j) := by
        intro i hi
        have hi' : i < n := List.mem_range.mp hi
        have hdelta : ∀ k : Nat, i < k →
            sumList (List.range k) (fun j => u i * u j * R i j) =
            u i * u i * R i i + sumList (List.range k) (fun j => if j == i then 0 else u i * u j * R i j) := by
          intro k; induction k with
          | zero => intro h; omega
          | succ m ih =>
            intro hlt
            rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero,
                sumList_append, sumList_cons, sumList_nil, Int.add_zero]
            by_cases hmi : m = i
            · subst hmi
              have hsame : sumList (List.range m) (fun j => u m * u j * R m j) =
                  sumList (List.range m) (fun j => if j == m then 0 else u m * u j * R m j) := by
                apply sumList_congr; intro j hj
                have : j < m := List.mem_range.mp hj
                simp [beq_false_of_ne (show j ≠ m by omega)]
              simp [hsame]; omega
            · have hne : (m == i) = false := beq_false_of_ne hmi
              rw [ih (by omega), hne]; simp; omega
        exact (hdelta n hi').symm
      rw [hexp1, hsym_abs]
      have hstep : sumList (List.range n) (fun i =>
            2 * ((R i i - sumList (List.range n) (fun j => if j == i then 0 else absR i j)) * (u i * u i))) +
          (sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) +
           sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i)))) =
          2 * sumList (List.range n) (fun i => u i * u i * R i i) := by
        have h2a : sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) +
            sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) =
            sumList (List.range n) (fun i => 2 * sumList (List.range n) (fun j => if j == i then 0 else absR i j * (u i * u i))) := by
          rw [← sumList_add]; apply sumList_congr; intro i _; omega
        rw [h2a, ← sumList_add, ← sumList_mul_left]
        apply sumList_congr; intro i _; exact hcomb i
      have htot : 2 * sumList (List.range n) (fun i => u i * u i * R i i) +
          2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => if j == i then 0 else u i * u j * R i j)) =
          2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
        rw [← Int.mul_add, ← sumList_add]
        congr 1; exact sumList_congr hdiag_off
      omega
    omega
  have hS2pos : 0 < S2 := Int.mul_pos hS hS
  have hdecomp : S2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * (w.getD i 0 * w.getD j 0 * μ (basis.getD i 0 ||| basis.getD j 0)))) =
      sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        u i * u j * dotList (qCols.getD i []) (qCols.getD j []))) +
      sumList (List.range n) (fun i => sumList (List.range n) (fun j => u i * u j * R i j)) := by
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro i _
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro j _
    dsimp only [R]
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm]
    omega
  have hmul_nn : 0 ≤ S2 * sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * (w.getD i 0 * w.getD j 0 * μ (basis.getD i 0 ||| basis.getD j 0)))) := by
    rw [hdecomp]; omega
  by_cases hnn : 0 ≤ sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
      u i * u j * (w.getD i 0 * w.getD j 0 * μ (basis.getD i 0 ||| basis.getD j 0))))
  · exact hnn
  · exfalso
    have hlt : sumList (List.range n) (fun i => sumList (List.range n) (fun j =>
        u i * u j * (w.getD i 0 * w.getD j 0 * μ (basis.getD i 0 ||| basis.getD j 0)))) < 0 := by omega
    have h1 := Int.mul_lt_mul_of_pos_left hlt hS2pos
    rw [Int.mul_zero] at h1
    exact Int.not_lt.mpr hmul_nn h1
def checkDiagDomRow (S2 : Int) (i bi : Nat) (wi : Int) (qi : List Int) (μ : Nat → Int)
    (rows : List (Nat × Nat × Int × List Int)) : Bool :=
  let rii := S2 * wi * wi * μ (bi ||| bi) - dotList qi qi
  let offSum := sumList rows (fun r =>
    let (j, bj, wj, qj) := r
    if j == i then 0 else
      let rij := S2 * wi * wj * μ (bi ||| bj) - dotList qi qj
      if rij < 0 then -rij else rij)
  decide (offSum ≤ rii)

def checkDiagDomPSDSlice (S : Int) (rows slice : List (Nat × Nat × Int × List Int)) (μ : Nat → Int) : Bool :=
  let S2 := S * S
  slice.all (fun r => checkDiagDomRow S2 r.1 r.2.1 r.2.2.1 r.2.2.2 μ rows)

theorem checkDiagDomPSD_of_rows (S : Int) (basis : List Nat) (w : List Int) (qCols : List (List Int)) (μ : Nat → Int)
    (rows : List (Nat × Nat × Int × List Int))
    (hrows : rows = (List.range basis.length).map (fun i => (i, basis.getD i 0, w.getD i 0, qCols.getD i [])))
    (hchk : checkDiagDomPSDSlice S rows rows μ = true) :
    checkDiagDomPSD S basis w qCols μ = true := by
  unfold checkDiagDomPSDSlice checkDiagDomRow at hchk
  unfold checkDiagDomPSD
  rw [hrows, List.all_map] at hchk
  rw [List.all_eq_true] at hchk ⊢
  intro i hi
  have h := hchk i hi
  simp only [Function.comp_apply, sumList_map] at h
  exact h

end Lasserre3CyclicSOS
'''


LEAN_PRIMAL_TAIL = r'''
private theorem mem_basis13_of_sub_pop2 (T : Nat) (hsub : isSubP 13 T) (hpop : popcountP 13 T ≤ 2) :
    ∃ i < basis13.length, basis13.getD i 0 = T := by
  let bits := (List.range 13).filter (fun i => T.testBit i)
  have hlen : bits.length ≤ 2 := hpop
  have hbits_sub : ∀ x ∈ bits, x < 13 ∧ T.testBit x = true := by
    intro x hx
    rw [List.mem_filter, List.mem_range] at hx
    exact hx
  have hT_eq : T = bits.foldl (fun m x => m ||| (1 <<< x)) 0 := by
    have hfold_bit : ∀ (L : List Nat) (acc i : Nat),
        (L.foldl (fun m x => m ||| (1 <<< x)) acc).testBit i = (acc.testBit i || L.any (fun x => x == i)) := by
      intro L
      induction L with
      | nil => intro acc i; simp
      | cons y ys ih =>
        intro acc i
        rw [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have hbeq : decide (y = i) = (y == i) := by
          by_cases h : y = i
          · subst h; simp
          · rw [decide_eq_false h, beq_false_of_ne h]
        rw [hbeq, Bool.or_assoc]
    apply Nat.eq_of_testBit_eq; intro i
    rw [hfold_bit, Nat.zero_testBit, Bool.false_or]
    cases hTi : T.testBit i with
    | true =>
      symm; rw [List.any_eq_true]
      refine ⟨i, ?_, beq_self_eq_true i⟩
      rw [List.mem_filter, List.mem_range]
      exact ⟨hsub i hTi, hTi⟩
    | false =>
      cases hany : bits.any (fun x => x == i) with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at hany
        obtain ⟨x, hx, hxi⟩ := hany
        have heq := beq_iff_eq.mp hxi; subst heq
        have := (hbits_sub x hx).2
        rw [hTi] at this; exact Bool.noConfusion this
  have hnod : bits.Nodup := (nodup_range 13).filter _
  have hcov0 : (List.range basis13.length).any (fun i => basis13.getD i 0 == 0) = true := rfl
  have hcov1 : (List.range 13).all (fun a => (List.range basis13.length).any (fun i => basis13.getD i 0 == (1 <<< a))) = true := rfl
  have hcov2 : (List.range 13).all (fun a => (List.range 13).all (fun b =>
      if a == b then true else (List.range basis13.length).any (fun i => basis13.getD i 0 == ((1 <<< a) ||| (1 <<< b))))) = true := rfl
  cases hbits_eq : bits with
  | nil =>
    rw [hbits_eq] at hT_eq; simp at hT_eq; subst hT_eq
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hcov0
    exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp heq⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hbits_eq] at hT_eq; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at hT_eq
      have ha13 : a < 13 := (hbits_sub a (by rw [hbits_eq]; exact List.mem_cons_self ..)).1
      have h1 := (List.all_eq_true.mp hcov1) a (List.mem_range.mpr ha13)
      obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h1
      exact ⟨i, List.mem_range.mp hi, by rw [beq_iff_eq.mp heq, ← hT_eq]⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rw [hbits_eq] at hT_eq; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at hT_eq
        have ha13 : a < 13 := (hbits_sub a (by rw [hbits_eq]; exact List.mem_cons_self ..)).1
        have hb13 : b < 13 := (hbits_sub b (by rw [hbits_eq]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))).1
        have hab : a ≠ b := by
          rw [hbits_eq, List.nodup_cons] at hnod
          intro heq; subst heq; exact hnod.1 (List.mem_cons_self ..)
        have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcov2) a (List.mem_range.mpr ha13))) b (List.mem_range.mpr hb13)
        rw [beq_false_of_ne hab] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h1
        exact ⟨i, List.mem_range.mp hi, by rw [beq_iff_eq.mp heq, ← hT_eq]⟩
      | cons c rest3 =>
        rw [hbits_eq] at hlen; simp at hlen

theorem mu13_feasible : CyclicLasserrePos 13 2 10000 mu13 where
  D_pos := by omega
  norm := rfl
  ap3_zero := fun S hS => lookupIntTree_ap3_zero mu13Tree S check_mu13_tree (has3APMod13B_of_has3APMod hS)
  bounds := fun S _ _ => lookupIntTree_bounds (by omega) mu13Tree S check_mu13_tree
  sos := by
    intro poly hpoly
    have hbasis_nodup : basis13.Nodup := by decide
    let cVec : Nat → Int := fun i =>
      sumList poly (fun ct => if ct.2 == basis13.getD i 0 then ct.1 else 0)
    have hsum_eq : ∀ (f : Nat → Int),
        sumList poly (fun ct => ct.1 * f ct.2) =
        sumList (List.range basis13.length) (fun i => cVec i * f (basis13.getD i 0)) := by
      intro f
      have h1 : ∀ i ∈ List.range basis13.length,
          cVec i * f (basis13.getD i 0) =
          sumList poly (fun ct => if ct.2 == basis13.getD i 0 then ct.1 * f ct.2 else 0) := by
        intro i _
        dsimp only [cVec]
        rw [← sumList_mul_right]
        apply sumList_congr; intro ct _
        cases hEq : (ct.2 == basis13.getD i 0) with
        | false => simp
        | true => simp [beq_iff_eq.mp hEq]
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro ct hct
      obtain ⟨i0, hi0, hbi0⟩ := mem_basis13_of_sub_pop2 ct.2 (hpoly ct hct).1 (hpoly ct hct).2
      have huniq : ∀ j < basis13.length, basis13.getD j 0 = ct.2 → j = i0 := by
        intro j hj hbj
        rw [← hbi0] at hbj
        have h1' : basis13[j] = basis13[i0] := by
          rw [list_getD_eq_getElem _ _ _ hj, list_getD_eq_getElem _ _ _ hi0] at hbj
          exact hbj
        have hnod_inj : ∀ {L : List Nat}, L.Nodup → ∀ {a b : Nat} (ha : a < L.length) (hb : b < L.length), L[a] = L[b] → a = b := by
          intro L
          induction L with
          | nil => intro _ _ _ ha; simp at ha
          | cons z zs ih =>
            intro hnd a b ha hb heq
            rw [List.nodup_cons] at hnd
            cases a with
            | zero =>
              cases b with
              | zero => rfl
              | succ b' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                exact False.elim (hnd.1 (heq ▸ List.getElem_mem _))
            | succ a' =>
              cases b with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem _))
              | succ b' =>
                simp only [List.getElem_cons_succ] at heq
                exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq)
        exact hnod_inj hbasis_nodup hj hi0 h1'
      have hpick : ∀ k : Nat, i0 < k → k ≤ basis13.length →
          sumList (List.range k) (fun i => if ct.2 == basis13.getD i 0 then ct.1 * f ct.2 else 0) = ct.1 * f ct.2 := by
        intro k
        induction k with
        | zero => intro h _; omega
        | succ m ih =>
          intro hlt hle
          rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
          by_cases hmi : m = i0
          · subst hmi
            have hzero : sumList (List.range m) (fun i => if ct.2 == basis13.getD i 0 then ct.1 * f ct.2 else 0) = 0 := by
              apply sumList_eq_zero; intro i hi
              have hi' : i < m := List.mem_range.mp hi
              have hne : ct.2 ≠ basis13.getD i 0 := fun heq => by have := huniq i (by omega) heq.symm; omega
              rw [beq_false_of_ne hne]; simp
            rw [hzero, Int.zero_add, hbi0, beq_self_eq_true]; simp
          · have hne : ct.2 ≠ basis13.getD m 0 := fun heq => hmi (huniq m (by omega) heq.symm)
            rw [ih (by omega) (by omega), beq_false_of_ne hne]; simp
      exact (hpick basis13.length hi0 (Nat.le_refl _)).symm
    have hquad_eq : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * mu13 (ct1.2 ||| ct2.2))) =
        sumList (List.range basis13.length) (fun i =>
          sumList (List.range basis13.length) (fun j =>
            cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0))) := by
      have h1 : ∀ ct1 : Int × Nat,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * mu13 (ct1.2 ||| ct2.2)) =
          ct1.1 * sumList (List.range basis13.length) (fun j => cVec j * mu13 (ct1.2 ||| basis13.getD j 0)) := by
        intro ct1
        have ha : sumList poly (fun ct2 => ct1.1 * ct2.1 * mu13 (ct1.2 ||| ct2.2)) =
            ct1.1 * sumList poly (fun ct2 => ct2.1 * mu13 (ct1.2 ||| ct2.2)) := by
          rw [← sumList_mul_left]; apply sumList_congr; intro ct2 _; simp [Int.mul_assoc]
        rw [ha, hsum_eq (fun s => mu13 (ct1.2 ||| s))]
      rw [sumList_congr (fun ct1 _ => h1 ct1), hsum_eq (fun s => sumList (List.range basis13.length) (fun j => cVec j * mu13 (s ||| basis13.getD j 0)))]
      apply sumList_congr; intro i _
      rw [← sumList_mul_left]
      apply sumList_congr; intro j _; simp [Int.mul_assoc]
    rw [hquad_eq]
    let u : Nat → Int := fun i => (4 / w13.getD i 0) * cVec i
    have hwu : ∀ i < basis13.length, w13.getD i 0 * u i = 4 * cVec i := by
      intro i hi
      have h := (List.all_eq_true.mp check_w13_div) i (List.mem_range.mpr hi)
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      dsimp only [u]
      rcases h with (h1 | h2) | h4
      · rw [h1]; omega
      · rw [h2]; omega
      · rw [h4]; omega
    have hqlen : ∀ i < basis13.length, (qCols13.getD i []).length ≤ basis13.length := by
      intro i hi
      exact of_decide_eq_true ((List.all_eq_true.mp check_qCols13_len) i (List.mem_range.mpr hi))
    have hpsd := checkDiagDomPSD_sound 1000 basis13 w13 qCols13 mu13 (by omega) hqlen check_mu13_psd u
    have h16 : sumList (List.range basis13.length) (fun i =>
        sumList (List.range basis13.length) (fun j =>
          u i * u j * (w13.getD i 0 * w13.getD j 0 * mu13 (basis13.getD i 0 ||| basis13.getD j 0)))) =
        16 * sumList (List.range basis13.length) (fun i =>
          sumList (List.range basis13.length) (fun j =>
            cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0))) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro i hi
      rw [← sumList_mul_left]
      apply sumList_congr; intro j hj
      have hi' := hwu i (List.mem_range.mp hi)
      have hj' := hwu j (List.mem_range.mp hj)
      have h1 : u i * u j * (w13.getD i 0 * w13.getD j 0 * mu13 (basis13.getD i 0 ||| basis13.getD j 0)) =
          (w13.getD i 0 * u i) * (w13.getD j 0 * u j) * mu13 (basis13.getD i 0 ||| basis13.getD j 0) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, hi', hj']
      have h4 : (4 : Int) * 4 = 16 := rfl
      calc (4 * cVec i) * (4 * cVec j) * mu13 (basis13.getD i 0 ||| basis13.getD j 0)
          = (4 * 4) * (cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0)) := by
            rw [Int.mul_assoc 4 (cVec i), Int.mul_left_comm (cVec i) 4 (cVec j), ← Int.mul_assoc 4 4, Int.mul_assoc (4 * 4)]
        _ = 16 * (cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0)) := by
            rw [h4]
    rw [h16] at hpsd
    omega

theorem mu13_obj : sumList (List.range 13) (fun x => mu13 (1 <<< x)) = 40859 := rfl

theorem l2_lower_Z13 :
    ∃ μ : Nat → Int, CyclicLasserrePos 13 2 10000 μ ∧
      sumList (List.range 13) (fun x => μ (1 <<< x)) = 40859 :=
  ⟨mu13, mu13_feasible, mu13_obj⟩

theorem tamper_mu13_psd_perturbation_rejected :
    checkDiagDomPSDSlice 1000 rows13 rows13_0 (fun S => if S == 0 then 0 else mu13 S) = false := rfl

end Lasserre3CyclicSOS
'''


def fmt_dual_def(tag, d):
    inv_s = "[" + ", ".join(str(x) for x in d["inv_tab"]) + "]"
    reps_s = "[" + ", ".join(str(x) for x in d["reps"]) + "]"
    orbs_s = "[" + ", ".join(str(x) for x in d["orb_masks"]) + "]"
    rw_s = "[" + ", ".join(f"({a}, {b}, {o})" for a, b, o in d["rep_wits"]) + "]"
    pr_s = "[\n  " + ",\n  ".join(d["pair_rows"]) + "\n]"
    cos_s = "[" + ", ".join(f"({x})" for x in d["cos_int"]) + "]"
    sin_s = "[" + ", ".join(f"({x})" for x in d["sin_int"]) + "]"
    terms_s = "[\n  " + ",\n  ".join(d["terms"]) + "\n]"
    return f"""
def invTab_{tag} : List Nat := {inv_s}
def reps_{tag} : List Nat := {reps_s}
def orbReps_{tag} : List Nat := {orbs_s}
def repWits_{tag} : List (Nat × Nat × Nat) := {rw_s}
def pairWits_{tag} : List (List (List PairWit)) := {pr_s}
def cosTab_{tag} : List Int := {cos_s}
def sinTab_{tag} : List Int := {sin_s}
def terms_{tag} : List SOSTerm := {terms_s}
def cert_{tag} : DualCert :=
  ⟨{d['p']}, invTab_{tag}, reps_{tag}, orbReps_{tag}, repWits_{tag}, pairWits_{tag}, cosTab_{tag}, sinTab_{tag}, terms_{tag}⟩
"""


def main():
    certs = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    d11 = build_dual_lean_data(11, certs["l3_int_sos_duals"]["11"])
    d13 = build_dual_lean_data(13, certs["l3_int_sos_duals"]["13"])
    p13 = build_z13_l2_primal_data()

    # 1. Theory module: lean/Lasserre3Theory.lean
    theory_out = OUT.parent / "Lasserre3Theory.lean"
    theory_src = LEAN_SECTIONS_1_2 + LEAN_SECTION_3 + LEAN_SECTION_4 + LEAN_SECTION_4B + LEAN_SECTION_5
    theory_out.write_text(theory_src, encoding="utf-8")

    # 2. Dual certificates module: lean/Lasserre3DualCerts.lean
    duals_out = OUT.parent / "Lasserre3DualCerts.lean"
    duals_src = f"""import Lasserre3Theory

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace Lasserre3CyclicSOS
{fmt_dual_def("Z11", d11)}
{fmt_dual_def("Z13", d13)}

theorem check_Z11_dual : checkDualCert cert_Z11 40006 10000 = true := rfl
theorem check_Z13_dual : checkDualCert cert_Z13 40001 10000 = true := rfl

theorem l3_upper_Z11 (D : Int) (μ : Nat → Int) (hμ : CyclicLasserrePos 11 3 D μ) :
    10000 * sumList (List.range 11) (fun x => μ (1 <<< x)) ≤ 40006 * D :=
  checkDualCert_sound cert_Z11 40006 10000 check_Z11_dual D μ hμ

theorem alpha3_Z11_le_4 (A : Nat) (hfree : is3APFreeMod 11 A) : popcountP 11 A ≤ 4 := by
  have h := l3_upper_Z11 1 (indicator A) (indicator_feasible 11 3 A hfree)
  rw [indicator_obj] at h; omega

theorem l3_upper_Z13 (D : Int) (μ : Nat → Int) (hμ : CyclicLasserrePos 13 3 D μ) :
    10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40001 * D :=
  checkDualCert_sound cert_Z13 40001 10000 check_Z13_dual D μ hμ

theorem alpha3_Z13_le_4 (A : Nat) (hfree : is3APFreeMod 13 A) : popcountP 13 A ≤ 4 := by
  have h := l3_upper_Z13 1 (indicator A) (indicator_feasible 13 3 A hfree)
  rw [indicator_obj] at h; omega

theorem tamper_Z13_tighter_bound_rejected : checkDualCert cert_Z13 40000 10000 = false := rfl
theorem tamper_Z13_dropped_square_rejected :
    checkDualCert {{ cert_Z13 with terms := cert_Z13.terms.tail }} 40001 10000 = false := rfl

end Lasserre3CyclicSOS
"""
    duals_out.write_text(duals_src, encoding="utf-8")

    # 3. Primal data + 4-slice sharded PSD check
    cols = p13["q_cols"]
    basis = p13["basis_masks"]
    ws = p13["w"]
    step = 23
    q_defs, r_defs = [], []
    q_names, r_names = [], []
    for idx in range(0, len(cols), step):
        k = idx // step
        qname = f"qCols13_{k}"
        rname = f"rows13_{k}"
        q_names.append(qname)
        r_names.append(rname)
        q_body = "[\n  " + ",\n  ".join("[" + ", ".join(f"({x})" for x in col) + "]" for col in cols[idx : idx + step]) + "\n]"
        r_entries = []
        for j in range(idx, min(idx + step, len(cols))):
            q_s = "[" + ", ".join(f"({x})" for x in cols[j]) + "]"
            r_entries.append(f"({j}, {basis[j]}, ({ws[j]}), {q_s})")
        r_body = "[\n  " + ",\n  ".join(r_entries) + "\n]"
        q_defs.append(f"def {qname} : List (List Int) := {q_body}")
        r_defs.append(f"def {rname} : List (Nat × Nat × Int × List Int) := {r_body}")

    basis13_s = "[" + ", ".join(str(x) for x in basis) + "]"
    w13_s = "[" + ", ".join(f"({x})" for x in ws) + "]"

    primal_data_out = OUT.parent / "Lasserre3PrimalData.lean"
    primal_data_src = f"""import Lasserre3Theory

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace Lasserre3CyclicSOS

def basis13 : List Nat := {basis13_s}
def w13 : List Int := {w13_s}
{chr(10).join(q_defs)}
def qCols13 : List (List Int) := {" ++ ".join(q_names)}
{chr(10).join(r_defs)}
def rows13 : List (Nat × Nat × Int × List Int) := {" ++ ".join(r_names)}
def mu13Tree : IntTree := {p13['tree_str']}
def mu13 (S : Nat) : Int := lookupIntTree mu13Tree S

theorem check_mu13_tree : checkIntTree13 10000 mu13Tree = true := rfl
theorem check_qCols13_len : (List.range basis13.length).all (fun i => decide ((qCols13.getD i []).length ≤ basis13.length)) = true := rfl
theorem check_w13_div : (List.range basis13.length).all (fun i =>
    let wi := w13.getD i 0; (wi == 1) || (wi == 2) || (wi == 4)) = true := rfl
theorem check_rows13_eq :
    rows13 = (List.range basis13.length).map (fun i => (i, basis13.getD i 0, w13.getD i 0, qCols13.getD i [])) := rfl

end Lasserre3CyclicSOS
"""
    primal_data_out.write_text(primal_data_src, encoding="utf-8")

    # Shard the 4 PSD slices into 2 tiny verifier files (46 rows each)
    primal_a_out = OUT.parent / "Lasserre3PrimalSliceA.lean"
    primal_a_out.write_text("""import Lasserre3PrimalData

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Lasserre3CyclicSOS

theorem check_psd_0 : checkDiagDomPSDSlice 1000 rows13 rows13_0 mu13 = true := rfl
theorem check_psd_1 : checkDiagDomPSDSlice 1000 rows13 rows13_1 mu13 = true := rfl

end Lasserre3CyclicSOS
""", encoding="utf-8")

    primal_b_out = OUT.parent / "Lasserre3PrimalSliceB.lean"
    primal_b_out.write_text("""import Lasserre3PrimalData

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Lasserre3CyclicSOS

theorem check_psd_2 : checkDiagDomPSDSlice 1000 rows13 rows13_2 mu13 = true := rfl
theorem check_psd_3 : checkDiagDomPSDSlice 1000 rows13 rows13_3 mu13 = true := rfl

end Lasserre3CyclicSOS
""", encoding="utf-8")

    primal_out = OUT.parent / "Lasserre3PrimalZ13.lean"
    primal_src = """import Lasserre3PrimalSliceA
import Lasserre3PrimalSliceB

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace Lasserre3CyclicSOS

theorem check_mu13_psd : checkDiagDomPSD 1000 basis13 w13 qCols13 mu13 = true := by
  apply checkDiagDomPSD_of_rows 1000 basis13 w13 qCols13 mu13 rows13 check_rows13_eq
  unfold checkDiagDomPSDSlice
  change (rows13_0 ++ rows13_1 ++ rows13_2 ++ rows13_3).all _ = true
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨check_psd_0, check_psd_1⟩, check_psd_2⟩, check_psd_3⟩
""" + LEAN_PRIMAL_TAIL
    primal_out.write_text(primal_src, encoding="utf-8")

    # 4. Top-level headline module: lean/Lasserre3CyclicSOS.lean
    top_src = """import Lasserre3DualCerts
import Lasserre3PrimalZ13

set_option autoImplicit false

namespace Lasserre3CyclicSOS

/-- **HEADLINE THEOREM A.1 (Unconditional Strict Lasserre Hierarchy Separation `L_3^+ < L_2^+` on `Z_13`):**
    With ZERO symmetry assumptions, ZERO floats, ZERO Mathlib, and ZERO `Classical.choice`:
      `α_3(Z_13) = 4 ≤ L_3^+(Z_13) ≤ 40001/10000 < 40859/10000 ≤ L_2^+(Z_13)`! -/
theorem strict_L3_lt_L2_separation_Z13 :
    (∀ A : Nat, is3APFreeMod 13 A → popcountP 13 A ≤ 4) ∧
    (∀ (D : Int) (μ : Nat → Int), CyclicLasserrePos 13 3 D μ →
      10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40001 * D) ∧
    (∃ μ : Nat → Int, CyclicLasserrePos 13 2 10000 μ ∧
      sumList (List.range 13) (fun x => μ (1 <<< x)) = 40859) ∧
    (40001 < 40859) :=
  ⟨alpha3_Z13_le_4, l3_upper_Z13, l2_lower_Z13, by omega⟩

end Lasserre3CyclicSOS
"""
    OUT.write_text(top_src, encoding="utf-8")
    print(f"Wrote modular Pillar A suite: Theory ({len(theory_src)}B), DualCerts ({len(duals_src)}B), PrimalData ({len(primal_data_src)}B), SliceA/B, PrimalZ13, Lasserre3CyclicSOS | Z_13 PSD margin=+{p13['margin']}")


if __name__ == "__main__":
    main()
