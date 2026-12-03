#!/usr/bin/env python3
"""Generate standalone zero-Mathlib lean/NonAbelianOrder16Atlas.lean.

Kernel-proves in Lean 4.35.0 (zero sorry, zero native_decide, zero Classical.choice):
  - All 14 isomorphism classes of groups of order 16 satisfy the literal group axioms
  - All 91 pairs are pairwise non-isomorphic (via proven isomorphism invariants)
  - Exact alpha_3(G), alpha_4(G), and alpha_4^{2s}(G) for ALL 14 groups (42 exact values!)
  - Theorem C.1: Quantum Pauli group P_1 = D_8 * C_4 isospectral 4-AP drop (10 < 12)
  - Theorem C.2: Opposite-sign 3-AP isospectral lift (6 < 8)
  - Theorem C.3: Modular M_16 two-sided 4-AP splitting (8 < 10)
  - Negative tamper controls
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).parent))
from order16_atlas import build_all_14_order16, extract_aps, solve_alpha

OUT_DEFS = ROOT / "lean" / "NonAbelianOrder16Defs.lean"
OUT_PARTA = ROOT / "lean" / "NonAbelianOrder16PartA.lean"
OUT_ATLAS = ROOT / "lean" / "NonAbelianOrder16Atlas.lean"


def mask_of(pts):
    m = 0
    for x in pts:
        m |= (1 << x)
    return m


def lean_table_def(lean_name, T):
    # Direct Fin 16 table using precomputed f0..f15 constants (ZERO Nat.mod in kernel!).
    lines = [f"def {lean_name}Mul (a b : E16) : E16 :="]
    lines.append("  match a.val with")
    for i in range(16):
        row = T[i]
        arms = " ".join(f"| {j} => f{row[j]}" for j in range(15)) + f" | _ => f{row[15]}"
        if i < 15:
            lines.append(f"  | {i} => match b.val with {arms}")
        else:
            lines.append(f"  | _ => match b.val with {arms}")
    lines.append(f"def {lean_name} : Group16 := ⟨{lean_name}Mul⟩")
    return "\n".join(lines)


def extract_aps_with_wit(T, k, two_sided=False):
    n = len(T)
    seen = {}
    if not two_sided:
        for a in range(n):
            for g in range(n):
                pts = [a]
                cur = a
                for _ in range(k - 1):
                    cur = T[cur][g]
                    pts.append(cur)
                if len(set(pts)) == k:
                    m = mask_of(pts)
                    if m not in seen:
                        seen[m] = (a, g)
    else:
        for a in range(n):
            for g in range(n):
                for h in range(n):
                    pts = [a]
                    cur = a
                    for _ in range(k - 1):
                        cur = T[T[g][cur]][h]
                        pts.append(cur)
                    if len(set(pts)) == k:
                        m = mask_of(pts)
                        if m not in seen:
                            seen[m] = (a, g, h)
    items = sorted(seen.items())
    # Reorder in balanced-BST insertion order so NatBST has depth <= 7!
    def mid_order(arr):
        if not arr:
            return []
        m = len(arr) // 2
        return [arr[m]] + mid_order(arr[:m]) + mid_order(arr[m+1:])
    return mid_order(items)


def build_upper_cert(E, avail, cur, need):
    pc = avail.bit_count()
    if pc < need:
        return "UpperCert.count"
    active = []
    unit_v = -1
    for e in E:
        if (e & ~(cur | avail)) != 0:
            continue
        rem = e & avail
        if rem == 0:
            return f"(UpperCert.hit {e})"
        active.append((e, rem))
        if rem.bit_count() == 1:
            unit_v = rem.bit_length() - 1
    active.sort(key=lambda x: x[1].bit_count())
    used = 0
    packed = []
    for e, rem in active:
        if (rem & used) == 0:
            packed.append(e)
            used |= rem
            if pc - len(packed) < need:
                es_str = "[" + ", ".join(str(x) for x in packed) + "]"
                return f"(UpperCert.pack {es_str})"
    if unit_v >= 0:
        v = unit_v
    else:
        deg = [0] * 16
        for e, rem in active:
            w = 8 if rem.bit_count() == 2 else (2 if rem.bit_count() == 3 else 1)
            x = rem
            while x:
                b = x & -x
                deg[b.bit_length() - 1] += w
                x ^= b
        v = max((i for i in range(16) if (avail >> i) & 1), key=lambda i: deg[i])
    av2 = avail ^ (1 << v)
    c_in = build_upper_cert(E, av2, cur | (1 << v), need - 1)
    c_out = build_upper_cert(E, av2, cur, need)
    return f"(UpperCert.split {v} {c_in} {c_out})"


def main():
    groups = build_all_14_order16()
    lean_names = [
        "G_C16", "G_C4xC4", "G_C8xC2", "G_C4xC2sq", "G_C2pow4",
        "G_D16", "G_SD16", "G_M16", "G_Q16", "G_C4semiC4",
        "G_D8xC2", "G_Q8xC2", "G_Pauli", "G_C4xC2semiC2"
    ]
    abelian_set = {"G_C16", "G_C4xC4", "G_C8xC2", "G_C4xC2sq", "G_C2pow4"}
    assert len(groups) == len(lean_names) == 14

    defs = []
    exact_data = []
    for (sg, name, T), lname in zip(groups, lean_names):
        defs.append(f"/-- `{sg}`: `{name}` -/\n" + lean_table_def(lname, T))
        aps3 = extract_aps(T, 3, False)
        a3, w3 = solve_alpha(16, aps3)
        w3_wit = extract_aps_with_wit(T, 3, False)
        e3_masks = [m for m, _ in w3_wit]
        c3 = build_upper_cert(e3_masks, (1 << 16) - 1, 0, a3 + 1)

        aps4 = extract_aps(T, 4, False)
        a4, w4 = solve_alpha(16, aps4)
        w4_wit = extract_aps_with_wit(T, 4, False)
        e4_masks = [m for m, _ in w4_wit]
        c4 = build_upper_cert(e4_masks, (1 << 16) - 1, 0, a4 + 1)

        is_ab = lname in abelian_set
        if is_ab:
            a4_2s, w4_2s, w42_wit, c42 = a4, w4, [], ""
        else:
            aps4_2s = extract_aps(T, 4, True)
            a4_2s, w4_2s = solve_alpha(16, aps4_2s)
            w42_wit = extract_aps_with_wit(T, 4, True)
            e42_masks = [m for m, _ in w42_wit]
            c42 = build_upper_cert(e42_masks, (1 << 16) - 1, 0, a4_2s + 1)

        exact_data.append({
            "sg": sg, "name": name, "lname": lname, "is_ab": is_ab,
            "n3": len(aps3), "a3": a3, "w3": mask_of(w3), "e3": w3_wit, "c3": c3,
            "n4": len(aps4), "a4": a4, "w4": mask_of(w4), "e4": w4_wit, "c4": c4,
            "a4_2s": a4_2s, "w4_2s": mask_of(w4_2s), "e42": w42_wit, "c42": c42,
        })

    # Emit group-axiom theorems (for Defs) and exact extremal theorems (sharded PartA / Atlas)!
    isgroup_blocks = []
    thm_blocks_a = []
    thm_blocks_b = []
    for idx, d in enumerate(exact_data):
        ln = d["lname"]
        isgroup_blocks.append(f"theorem isGroup_{ln} : {ln}.IsGroup := checkIsGroup_sound {ln} rfl")
        e3_str = "[" + ", ".join(f"({m}, {a}, {g})" for m, (a, g) in d["e3"]) + "]"
        e4_str = "[" + ", ".join(f"({m}, {a}, {g})" for m, (a, g) in d["e4"]) + "]"
        if d["is_ab"]:
            block42 = f"""theorem exact_alpha4_2s_{ln} : ExactAlpha4TwoSided {ln} {d['a4']} :=
  exactAlpha4TwoSided_of_abelian {ln} {d['a4']} isGroup_{ln} rfl exact_alpha4_{ln}"""
        else:
            e42_str = "[" + ", ".join(f"({m}, {a}, {g}, {h})" for m, (a, g, h) in d["e42"]) + "]"
            block42 = f"""def ew42_{ln} : List (Nat × Nat × Nat × Nat) := {e42_str}
def e42_{ln} : List Nat := ew42_{ln}.map Prod.fst
def cert42_{ln} : UpperCert := {d['c42']}
theorem exact_alpha4_2s_{ln} : ExactAlpha4TwoSided {ln} {d['a4_2s']} :=
  exactAlpha4TwoSided_of_cert {ln} ew42_{ln} {d['a4_2s']} {d['w4_2s']} cert42_{ln} rfl ⟨rfl, rfl⟩ rfl"""
        blk = f"""
def ew3_{ln} : List (Nat × Nat × Nat) := {e3_str}
def ew4_{ln} : List (Nat × Nat × Nat) := {e4_str}
def e3_{ln} : List Nat := ew3_{ln}.map Prod.fst
def e4_{ln} : List Nat := ew4_{ln}.map Prod.fst
def cert3_{ln} : UpperCert := {d['c3']}
def cert4_{ln} : UpperCert := {d['c4']}
theorem exact_alpha3_{ln} : ExactAlpha3 {ln} {d['a3']} :=
  exactAlpha3_of_cert {ln} ew3_{ln} {d['a3']} {d['w3']} cert3_{ln} rfl ⟨rfl, rfl⟩ rfl
theorem exact_alpha4_{ln} : ExactAlpha4 {ln} {d['a4']} :=
  exactAlpha4_of_cert {ln} ew4_{ln} {d['a4']} {d['w4']} cert4_{ln} rfl ⟨rfl, rfl⟩ rfl
{block42}"""
        if idx < 9:
            thm_blocks_a.append(blk)
        else:
            thm_blocks_b.append(blk)

    all_list = ", ".join(lean_names)

    defs_src = f'''/-!
# Complete Non-Abelian & Abelian 3-AP / 4-AP Atlas for All 14 Groups of Order 16

Standalone zero-Mathlib Lean 4.35.0 formalization (zero `sorry`, zero `native_decide`,
zero `Classical.choice`, strictly `[propext, Quot.sound]`):

1. Explicit multiplication tables for ALL 14 isomorphism classes of groups of order 16
   (5 Abelian + 9 Non-Abelian), each kernel-certified to satisfy the literal group axioms.
2. Constructive proof of group-isomorphism invariance of `(orderCount, centerSize,
   centerOrderCount, numSquares)`, certifying that ALL `C(14, 2) = 91` pairs are
   provably pairwise non-isomorphic (`all14_pairwise_noniso`).
3. Exact machine-checked values of ALL THREE extremal constants — `α_3(G)`, `α_4(G)` (1-sided),
   and `α_4^{{2s}}(G)` (2-sided) — across ALL 14 groups (`42` exact theorems, both verified
   witness lower bounds and exhaustive branch-and-bound upper bounds).
4. **Headline Isospectral Non-Abelian Splitting Theorems (Minimal Possible Group Order `16`):**
   - **Theorem C.1 (Quantum Pauli Group `P_1 = D_8 * C_4` 4-AP Drop):**
     `G_Pauli`, `G_C4xC2sq`, and `G_C4xC2semiC2` have IDENTICAL element-order profile
     `{{1:1, 2:7, 4:8}}`, IDENTICAL `#3AP = 64` and `α_3 = 8`, IDENTICAL `#4AP = 16`,
     YET `α_4(G_Pauli) = 10 < 12 = α_4(G_C4xC2sq) = α_4(G_C4xC2semiC2)`!
   - **Theorem C.2 (Opposite-Sign 3-AP Lift):**
     `G_C4xC4`, `G_C4semiC4`, and `G_Q8xC2` have IDENTICAL order profile `{{1:1, 2:3, 4:12}}`
     and IDENTICAL `#3AP = 96`, YET `α_3(G_C4xC4) = 6 < 8 = α_3(G_C4semiC4) = α_3(G_Q8xC2)`!
   - **Theorem C.3 (Two-Sided 4-AP Modular Splitting):**
     `G_M16` and `G_C8xC2` have IDENTICAL order profile `{{1:1, 2:3, 4:4, 8:8}}` and
     IDENTICAL 1-sided `α_3 = 8, α_4 = 10` (`#4AP = 72`), YET
     `α_4^{{2s}}(G_M16) = 8 < 10 = α_4^{{2s}}(G_C8xC2)`!
-/

set_option autoImplicit false

namespace NonAbelianOrder16Atlas

/-! ## 1. Finite Group Structure, Axioms, and Isomorphism Invariants on `Fin 16` -/

abbrev E16 := Fin 16
def f0  : E16 := ⟨0,  by decide⟩
def f1  : E16 := ⟨1,  by decide⟩
def f2  : E16 := ⟨2,  by decide⟩
def f3  : E16 := ⟨3,  by decide⟩
def f4  : E16 := ⟨4,  by decide⟩
def f5  : E16 := ⟨5,  by decide⟩
def f6  : E16 := ⟨6,  by decide⟩
def f7  : E16 := ⟨7,  by decide⟩
def f8  : E16 := ⟨8,  by decide⟩
def f9  : E16 := ⟨9,  by decide⟩
def f10 : E16 := ⟨10, by decide⟩
def f11 : E16 := ⟨11, by decide⟩
def f12 : E16 := ⟨12, by decide⟩
def f13 : E16 := ⟨13, by decide⟩
def f14 : E16 := ⟨14, by decide⟩
def f15 : E16 := ⟨15, by decide⟩
abbrev e0 : E16 := f0

def fins16 : List E16 := [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15]

theorem mem_fins16 (x : E16) : x ∈ fins16 := by
  revert x
  decide

theorem nodup_fins16 : fins16.Nodup := by decide

structure Group16 where
  mul : E16 → E16 → E16

/-- Literal finite group axioms on `Fin 16` with identity `0`. -/
def Group16.IsGroup (G : Group16) : Prop :=
  (∀ x : E16, G.mul e0 x = x ∧ G.mul x e0 = x) ∧
  (∀ a b c : E16, G.mul (G.mul a b) c = G.mul a (G.mul b c)) ∧
  (∀ x : E16, ∃ y : E16, G.mul x y = e0 ∧ G.mul y x = e0)

/-- Zero-overhead finite universal/existential quantification over `fins16`. -/
def all16 (p : E16 → Bool) : Bool := fins16.all p
def any16 (p : E16 → Bool) : Bool := fins16.any p

theorem all16_iff (p : E16 → Bool) : all16 p = true ↔ ∀ x : E16, p x = true := by
  unfold all16
  rw [List.all_eq_true]
  constructor
  · intro h x; exact h x (mem_fins16 x)
  · intro h x _; exact h x

theorem any16_iff (p : E16 → Bool) : any16 p = true ↔ ∃ x : E16, p x = true := by
  unfold any16
  rw [List.any_eq_true]
  constructor
  · intro ⟨x, _, hx⟩; exact ⟨x, hx⟩
  · intro ⟨x, hx⟩; exact ⟨x, mem_fins16 x, hx⟩

def checkIsGroup (G : Group16) : Bool :=
  all16 (fun x => (G.mul e0 x == x) && (G.mul x e0 == x)) &&
  all16 (fun a => all16 (fun b => all16 (fun c => G.mul (G.mul a b) c == G.mul a (G.mul b c)))) &&
  all16 (fun x => any16 (fun y => (G.mul x y == e0) && (G.mul y x == e0)))

theorem checkIsGroup_sound (G : Group16) (h : checkIsGroup G = true) : G.IsGroup := by
  unfold checkIsGroup at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hid, hassoc⟩, hinv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx := (all16_iff _).mp hid x
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact hx
  · intro a b c
    have ha := (all16_iff _).mp hassoc a
    have hb := (all16_iff _).mp ha b
    have hc := (all16_iff _).mp hb c
    exact beq_iff_eq.mp hc
  · intro x
    have hx := (all16_iff _).mp hinv x
    obtain ⟨y, hy⟩ := (any16_iff _).mp hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hy
    exact ⟨y, hy⟩

/-- Literal group isomorphism `G ≃ H` on `Fin 16`. -/
structure GroupIso (G H : Group16) where
  toFun : E16 → E16
  invFun : E16 → E16
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- Iterated power `x^k` in `G`. -/
def gpow (G : Group16) (x : E16) : Nat → E16
  | 0 => e0
  | k + 1 => G.mul (gpow G x k) x

theorem GroupIso.map_e0 {{G H : Group16}} (hG : G.IsGroup) (hH : H.IsGroup) (φ : GroupIso G H) :
    φ.toFun e0 = e0 := by
  obtain ⟨y, _, hyL⟩ := hH.2.2 (φ.toFun e0)
  have h1 : φ.toFun (G.mul e0 e0) = H.mul (φ.toFun e0) (φ.toFun e0) := φ.map_mul e0 e0
  rw [(hG.1 e0).1] at h1
  have h2 : H.mul y (φ.toFun e0) = H.mul y (H.mul (φ.toFun e0) (φ.toFun e0)) := congrArg (H.mul y) h1
  rw [hyL, ← hH.2.1 y (φ.toFun e0) (φ.toFun e0), hyL, (hH.1 (φ.toFun e0)).1] at h2
  exact h2.symm

theorem GroupIso.map_gpow {{G H : Group16}} (hG : G.IsGroup) (hH : H.IsGroup) (φ : GroupIso G H)
    (x : E16) : ∀ k : Nat, φ.toFun (gpow G x k) = gpow H (φ.toFun x) k
  | 0 => φ.map_e0 hG hH
  | k + 1 => by
    simp only [gpow, φ.map_mul, φ.map_gpow hG hH x k]

/-- Exact element order on `Fin 16`: smallest `k ∈ {{1..16}}` with `x^k = 0`. -/
def elemOrderAux (G : Group16) (x : E16) : Nat → Nat → Nat
  | 0, _ => 16
  | fuel + 1, k => if gpow G x k == e0 then k else elemOrderAux G x fuel (k + 1)

def elemOrder (G : Group16) (x : E16) : Nat := elemOrderAux G x 16 1

theorem GroupIso.map_elemOrder {{G H : Group16}} (hG : G.IsGroup) (hH : H.IsGroup) (φ : GroupIso G H)
    (x : E16) : elemOrder H (φ.toFun x) = elemOrder G x := by
  unfold elemOrder
  have haux : ∀ fuel k, elemOrderAux H (φ.toFun x) fuel k = elemOrderAux G x fuel k := by
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ f ih =>
      intro k
      simp only [elemOrderAux, ← φ.map_gpow hG hH x k]
      have hiff : (φ.toFun (gpow G x k) == e0) = (gpow G x k == e0) := by
        cases h1 : (gpow G x k == e0) with
        | true =>
          have eq1 : gpow G x k = e0 := beq_iff_eq.mp h1
          rw [eq1, φ.map_e0 hG hH]; simp
        | false =>
          cases h2 : (φ.toFun (gpow G x k) == e0) with
          | false => rfl
          | true =>
            have eq2 : φ.toFun (gpow G x k) = e0 := beq_iff_eq.mp h2
            rw [← φ.map_e0 hG hH] at eq2
            have eq3 : gpow G x k = e0 := by
              have := congrArg φ.invFun eq2
              rwa [φ.left_inv, φ.left_inv] at this
            rw [eq3] at h1; simp at h1
      rw [hiff, ih (k + 1)]
  exact haux 16 1

/-- Count elements of `Fin 16` satisfying Boolean predicate `p`. -/
def count16 (p : E16 → Bool) : Nat := (fins16.filter p).length

private theorem nodup_map_inj {{α β : Type}} {{f : α → β}} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {{L : List α}}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, heq⟩ := hm
    have := hinj y x heq
    subst this
    exact h.1 hy

/-- Bijection invariance of `count16`: if `f, g` are mutual inverses on `Fin 16` and `q (f x) = p x`,
    then `count16 q = count16 p`. -/
theorem count16_bijection (f g : E16 → E16)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (p q : E16 → Bool) (hpq : ∀ x, q (f x) = p x) :
    count16 q = count16 p := by
  unfold count16
  have hnodP : (fins16.filter p).Nodup := nodup_fins16.filter p
  have hnodQ : (fins16.filter q).Nodup := nodup_fins16.filter q
  have hfinj : ∀ x y, f x = f y → x = y := fun x y h => by
    have := congrArg g h; rwa [hfg, hfg] at this
  have hginj : ∀ x y, g x = g y → x = y := fun x y h => by
    have := congrArg f h; rwa [hgf, hgf] at this
  have h1 : ((fins16.filter p).map f).length ≤ (fins16.filter q).length := by
    apply (nodup_map_inj hfinj hnodP).length_le_of_subset
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [List.mem_filter] at hx ⊢
    exact ⟨mem_fins16 _, by rw [hpq]; exact hx.2⟩
  have h2 : ((fins16.filter q).map g).length ≤ (fins16.filter p).length := by
    apply (nodup_map_inj hginj hnodQ).length_le_of_subset
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_filter] at hy ⊢
    refine ⟨mem_fins16 _, ?_⟩
    have hq := hy.2
    rw [← hgf y, hpq] at hq
    exact hq
  rw [List.length_map] at h1 h2
  omega

/-- Isomorphism-invariant properties of `Group16`. -/
def isCentral (G : Group16) (x : E16) : Bool :=
  all16 (fun y => G.mul x y == G.mul y x)

def isSquare (G : Group16) (s : E16) : Bool :=
  any16 (fun x => G.mul x x == s)

def orderCount (G : Group16) (d : Nat) : Nat :=
  count16 (fun x => elemOrder G x == d)

def centerSize (G : Group16) : Nat :=
  count16 (isCentral G)

def centerOrder4Count (G : Group16) : Nat :=
  count16 (fun x => isCentral G x && (elemOrder G x == 4))

def numSquares (G : Group16) : Nat :=
  count16 (isSquare G)

/-- 8-tuple invariant signature separating ALL 14 groups of order 16! -/
def invSignature (G : Group16) : List Nat :=
  [orderCount G 2, orderCount G 4, orderCount G 8, orderCount G 16,
   centerSize G, centerOrder4Count G, numSquares G]

theorem GroupIso.map_isCentral {{G H : Group16}} (φ : GroupIso G H) (x : E16) :
    isCentral H (φ.toFun x) = isCentral G x := by
  cases hG : isCentral G x with
  | true =>
    apply (all16_iff _).mpr
    intro y
    have hc := beq_iff_eq.mp ((all16_iff _).mp hG (φ.invFun y))
    have hm := congrArg φ.toFun hc
    rw [φ.map_mul, φ.map_mul, φ.right_inv] at hm
    exact beq_iff_eq.mpr hm
  | false =>
    cases hH : isCentral H (φ.toFun x) with
    | false => rfl
    | true =>
      exfalso
      have hG' : isCentral G x = true := by
        apply (all16_iff _).mpr
        intro y
        have hc := beq_iff_eq.mp ((all16_iff _).mp hH (φ.toFun y))
        rw [← φ.map_mul, ← φ.map_mul] at hc
        have := congrArg φ.invFun hc
        rw [φ.left_inv, φ.left_inv] at this
        exact beq_iff_eq.mpr this
      rw [hG'] at hG; exact Bool.noConfusion hG

theorem GroupIso.map_isSquare {{G H : Group16}} (φ : GroupIso G H) (s : E16) :
    isSquare H (φ.toFun s) = isSquare G s := by
  cases hG : isSquare G s with
  | true =>
    obtain ⟨x, hx⟩ := (any16_iff _).mp hG
    have hx' := beq_iff_eq.mp hx
    apply (any16_iff _).mpr
    refine ⟨φ.toFun x, beq_iff_eq.mpr ?_⟩
    rw [← φ.map_mul, hx']
  | false =>
    cases hH : isSquare H (φ.toFun s) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨y, hy⟩ := (any16_iff _).mp hH
      have hy' := beq_iff_eq.mp hy
      have hG' : isSquare G s = true := by
        apply (any16_iff _).mpr
        refine ⟨φ.invFun y, beq_iff_eq.mpr ?_⟩
        have h1 : φ.toFun (G.mul (φ.invFun y) (φ.invFun y)) = φ.toFun s := by
          rw [φ.map_mul, φ.right_inv, hy']
        have h2 := congrArg φ.invFun h1
        rwa [φ.left_inv, φ.left_inv] at h2
      rw [hG'] at hG; exact Bool.noConfusion hG

/-- Master Isomorphism-Invariance Theorem: isomorphic order-16 groups have identical `invSignature`. -/
theorem GroupIso.map_invSignature {{G H : Group16}} (hG : G.IsGroup) (hH : H.IsGroup)
    (φ : GroupIso G H) : invSignature H = invSignature G := by
  have hord : ∀ d, orderCount H d = orderCount G d := fun d =>
    count16_bijection φ.toFun φ.invFun φ.left_inv φ.right_inv _ _
      (fun x => by simp [φ.map_elemOrder hG hH x])
  have hcen : centerSize H = centerSize G :=
    count16_bijection φ.toFun φ.invFun φ.left_inv φ.right_inv _ _
      (fun x => φ.map_isCentral x)
  have hco4 : centerOrder4Count H = centerOrder4Count G :=
    count16_bijection φ.toFun φ.invFun φ.left_inv φ.right_inv _ _
      (fun x => by simp [φ.map_isCentral x, φ.map_elemOrder hG hH x])
  have hsq : numSquares H = numSquares G :=
    count16_bijection φ.toFun φ.invFun φ.left_inv φ.right_inv _ _
      (fun x => φ.map_isSquare x)
  unfold invSignature
  rw [hord 2, hord 4, hord 8, hord 16, hcen, hco4, hsq]

theorem nonIso_of_sig_ne {{G H : Group16}} (hG : G.IsGroup) (hH : H.IsGroup)
    (hne : invSignature G ≠ invSignature H) : ¬ Nonempty (GroupIso G H) := by
  intro ⟨φ⟩
  exact hne (φ.map_invSignature hG hH).symm

/-! ## 2. Literal 3-AP, 1-Sided 4-AP, and 2-Sided 4-AP Extremal Semantics & Branch-and-Bound Soundness -/

def popcount16 (S : Nat) : Nat :=
  ((List.range 16).filter (fun i => S.testBit i)).length

def IsAP3 (G : Group16) (S : Nat) : Prop :=
  ∃ a g : E16,
    let b := G.mul a g
    let c := G.mul b g
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    S.testBit a.val = true ∧ S.testBit b.val = true ∧ S.testBit c.val = true

def AP3Free (G : Group16) (S : Nat) : Prop := ¬ IsAP3 G S

def IsAP4 (G : Group16) (S : Nat) : Prop :=
  ∃ a g : E16,
    let b := G.mul a g
    let c := G.mul b g
    let d := G.mul c g
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    S.testBit a.val = true ∧ S.testBit b.val = true ∧
    S.testBit c.val = true ∧ S.testBit d.val = true

def AP4Free (G : Group16) (S : Nat) : Prop := ¬ IsAP4 G S

def IsAP4TwoSided (G : Group16) (S : Nat) : Prop :=
  ∃ a g h : E16,
    let b := G.mul (G.mul g a) h
    let c := G.mul (G.mul g b) h
    let d := G.mul (G.mul g c) h
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    S.testBit a.val = true ∧ S.testBit b.val = true ∧
    S.testBit c.val = true ∧ S.testBit d.val = true

def AP4TwoSidedFree (G : Group16) (S : Nat) : Prop := ¬ IsAP4TwoSided G S

def ExactAlpha3 (G : Group16) (m : Nat) : Prop :=
  (∃ S : Nat, AP3Free G S ∧ popcount16 S = m) ∧
  (∀ S : Nat, AP3Free G S → popcount16 S ≤ m)

def ExactAlpha4 (G : Group16) (m : Nat) : Prop :=
  (∃ S : Nat, AP4Free G S ∧ popcount16 S = m) ∧
  (∀ S : Nat, AP4Free G S → popcount16 S ≤ m)

def ExactAlpha4TwoSided (G : Group16) (m : Nat) : Prop :=
  (∃ S : Nat, AP4TwoSidedFree G S ∧ popcount16 S = m) ∧
  (∀ S : Nat, AP4TwoSidedFree G S → popcount16 S ≤ m)

/-- Bitmask helpers for fast branch-and-bound on `Fin 16`. -/
def maskOf3 (a b c : E16) : Nat := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
def maskOf4 (a b c d : E16) : Nat := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val)

def hitEdge (S e : Nat) : Bool := (S &&& e) == e

theorem testBit_of_hitEdge {{S e i : Nat}} (hh : hitEdge S e = true) (he : e.testBit i = true) :
    S.testBit i = true := by
  unfold hitEdge at hh
  have h1 : (S &&& e) = e := beq_iff_eq.mp hh
  have h2 := congrArg (fun x => x.testBit i) h1
  rw [Nat.testBit_and, he, Bool.and_true] at h2
  exact h2

/-- Lightweight binary search tree for fast O(log |E|) membership testing in Lean's kernel. -/
inductive NatBST where
  | leaf
  | node (v : Nat) (l r : NatBST)

def insertBST (x : Nat) : NatBST → NatBST
  | .leaf => .node x .leaf .leaf
  | .node v l r =>
      if x == v then .node v l r
      else if x < v then .node v (insertBST x l) r
      else .node v l (insertBST x r)

def memBST (x : Nat) : NatBST → Bool
  | .leaf => false
  | .node v l r =>
      if x == v then true
      else if x < v then memBST x l
      else memBST x r

def ofListBSTAux : List Nat → NatBST → NatBST
  | [], t => t
  | x :: xs, t => ofListBSTAux xs (insertBST x t)

def ofListBST (L : List Nat) : NatBST := ofListBSTAux L .leaf

theorem memBST_insert_imp {{x y : Nat}} {{t : NatBST}} :
    memBST x (insertBST y t) = true → x = y ∨ memBST x t = true := by
  induction t with
  | leaf =>
    simp only [insertBST, memBST]
    intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> exact False.elim (Bool.false_ne_true h)
  | node v l r ihl ihr =>
    simp only [insertBST]
    by_cases hyv : y = v
    · subst hyv; simp only [beq_self_eq_true, ↓reduceIte]; exact Or.inr
    · have hbyv : (y == v) = false := beq_false_of_ne hyv
      simp only [hbyv, Bool.false_eq_true, ↓reduceIte]
      by_cases hyl : y < v
      · simp only [hyl, ↓reduceIte, memBST]
        intro h
        by_cases hxv : x = v
        · subst hxv; right; simp
        · have hbxv : (x == v) = false := beq_false_of_ne hxv
          simp only [hbxv, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hxl : x < v
          · simp only [hxl, ↓reduceIte] at h ⊢; exact ihl h
          · simp only [hxl, ↓reduceIte] at h ⊢; exact Or.inr h
      · simp only [hyl, ↓reduceIte, memBST]
        intro h
        by_cases hxv : x = v
        · subst hxv; right; simp
        · have hbxv : (x == v) = false := beq_false_of_ne hxv
          simp only [hbxv, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hxl : x < v
          · simp only [hxl, ↓reduceIte] at h ⊢; exact Or.inr h
          · simp only [hxl, ↓reduceIte] at h ⊢; exact ihr h

theorem mem_of_memBST_ofListBST {{L : List Nat}} {{x : Nat}}
    (h : memBST x (ofListBST L) = true) : x ∈ L := by
  have haux : ∀ (xs : List Nat) (t : NatBST),
      memBST x (ofListBSTAux xs t) = true → x ∈ xs ∨ memBST x t = true := by
    intro xs
    induction xs with
    | nil => intro t ht; exact Or.inr ht
    | cons y ys ih =>
      intro t ht
      rcases ih (insertBST y t) ht with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem y h1)
      · rcases memBST_insert_imp h2 with rfl | h3
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h3
  rcases haux L .leaf h with hmem | hleaf
  · exact hmem
  · exact False.elim (Bool.false_ne_true hleaf)

def mkE16 (n : Nat) : E16 := ⟨n % 16, Nat.mod_lt n (by decide)⟩

/-- O(1)-per-edge witness-tagged edge verification + O(log |E|) BST coverage check! -/
def checkEdges3 (G : Group16) (EW : List (Nat × Nat × Nat)) : Bool :=
  let T := ofListBST (EW.map Prod.fst)
  EW.all (fun (e, a0, g0) =>
    let a := mkE16 a0
    let g := mkE16 g0
    let b := G.mul a g
    let c := G.mul b g
    a != b && a != c && b != c && (maskOf3 a b c == e)) &&
  all16 (fun a => all16 (fun g =>
    let b := G.mul a g
    let c := G.mul b g
    if a != b && a != c && b != c then memBST (maskOf3 a b c) T else true))

def checkEdges4 (G : Group16) (EW : List (Nat × Nat × Nat)) : Bool :=
  let T := ofListBST (EW.map Prod.fst)
  EW.all (fun (e, a0, g0) =>
    let a := mkE16 a0
    let g := mkE16 g0
    let b := G.mul a g
    let c := G.mul b g
    let d := G.mul c g
    a != b && a != c && a != d && b != c && b != d && c != d && (maskOf4 a b c d == e)) &&
  all16 (fun a => all16 (fun g =>
    let b := G.mul a g
    let c := G.mul b g
    let d := G.mul c g
    if a != b && a != c && a != d && b != c && b != d && c != d then memBST (maskOf4 a b c d) T else true))

def checkEdges4TwoSided (G : Group16) (EW : List (Nat × Nat × Nat × Nat)) : Bool :=
  let T := ofListBST (EW.map Prod.fst)
  EW.all (fun (e, a0, g0, h0) =>
    let a := mkE16 a0
    let g := mkE16 g0
    let h := mkE16 h0
    let b := G.mul (G.mul g a) h
    let c := G.mul (G.mul g b) h
    let d := G.mul (G.mul g c) h
    a != b && a != c && a != d && b != c && b != d && c != d && (maskOf4 a b c d == e)) &&
  all16 (fun a => all16 (fun g => all16 (fun h =>
    let b := G.mul (G.mul g a) h
    let c := G.mul (G.mul g b) h
    let d := G.mul (G.mul g c) h
    if a != b && a != c && a != d && b != c && b != d && c != d then memBST (maskOf4 a b c d) T else true)))

def avoidsEdges (E : List Nat) (S : Nat) : Bool :=
  E.all (fun e => !hitEdge S e)

theorem hitEdge_maskOf3_iff (S : Nat) (a b c : E16) :
    hitEdge S (maskOf3 a b c) = true ↔
      S.testBit a.val = true ∧ S.testBit b.val = true ∧ S.testBit c.val = true := by
  constructor
  · intro hh
    have hbit : ∀ z : E16, (maskOf3 a b c).testBit z.val = true → S.testBit z.val = true :=
      fun z hz => testBit_of_hitEdge hh hz
    refine ⟨hbit a ?_, hbit b ?_, hbit c ?_⟩ <;>
      simp [maskOf3, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  · intro ⟨ha, hb, hc⟩
    unfold hitEdge
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    simp only [maskOf3, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h1 : a.val = i
    · subst h1; simp [ha]
    · by_cases h2 : b.val = i
      · subst h2; simp [h1, hb]
      · by_cases h3 : c.val = i
        · subst h3; simp [h1, h2, hc]
        · simp [h1, h2, h3]

theorem hitEdge_maskOf4_iff (S : Nat) (a b c d : E16) :
    hitEdge S (maskOf4 a b c d) = true ↔
      S.testBit a.val = true ∧ S.testBit b.val = true ∧
      S.testBit c.val = true ∧ S.testBit d.val = true := by
  constructor
  · intro hh
    have hbit : ∀ z : E16, (maskOf4 a b c d).testBit z.val = true → S.testBit z.val = true :=
      fun z hz => testBit_of_hitEdge hh hz
    refine ⟨hbit a ?_, hbit b ?_, hbit c ?_, hbit d ?_⟩ <;>
      simp [maskOf4, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  · intro ⟨ha, hb, hc, hd⟩
    unfold hitEdge
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    simp only [maskOf4, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h1 : a.val = i
    · subst h1; simp [ha]
    · by_cases h2 : b.val = i
      · subst h2; simp [h1, hb]
      · by_cases h3 : c.val = i
        · subst h3; simp [h1, h2, hc]
        · by_cases h4 : d.val = i
          · subst h4; simp [h1, h2, h3, hd]
          · simp [h1, h2, h3, h4]

theorem avoidsEdges3_iff {{G : Group16}} {{EW : List (Nat × Nat × Nat)}}
    (hE : checkEdges3 G EW = true) (S : Nat) :
    avoidsEdges (EW.map Prod.fst) S = true ↔ AP3Free G S := by
  unfold checkEdges3 at hE
  simp only [Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨hsub, hcov⟩ := hE
  unfold avoidsEdges AP3Free IsAP3
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro hall ⟨a, g, h1, h2, h3, ha, hb, hc⟩
    have hmem := (all16_iff _).mp ((all16_iff _).mp hcov a) g
    have hcond : (a != G.mul a g && a != G.mul (G.mul a g) g && G.mul a g != G.mul (G.mul a g) g) = true := by
      simp [h1, h2, h3]
    split at hmem
    · have hno := hall _ (mem_of_memBST_ofListBST hmem)
      have hhit := (hitEdge_maskOf3_iff S a (G.mul a g) (G.mul (G.mul a g) g)).mpr ⟨ha, hb, hc⟩
      rw [hno] at hhit; exact Bool.noConfusion hhit
    · rename_i hnc; exact False.elim (hnc (by simpa [Bool.and_eq_true] using hcond))
  · intro hfree e he
    rw [List.mem_map] at he
    obtain ⟨⟨e', a0, g0⟩, hmem, rfl⟩ := he
    have hcond := hsub (e', a0, g0) hmem
    simp only [bne_iff_ne, beq_iff_eq] at hcond
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, heq⟩ := hcond
    subst heq
    cases hh : hitEdge S (maskOf3 (mkE16 a0) (G.mul (mkE16 a0) (mkE16 g0)) (G.mul (G.mul (mkE16 a0) (mkE16 g0)) (mkE16 g0))) with
    | false => rfl
    | true =>
      obtain ⟨ha, hb, hc⟩ := (hitEdge_maskOf3_iff S (mkE16 a0) _ _).mp hh
      exact False.elim (hfree ⟨mkE16 a0, mkE16 g0, h1, h2, h3, ha, hb, hc⟩)

theorem avoidsEdges4_iff {{G : Group16}} {{EW : List (Nat × Nat × Nat)}}
    (hE : checkEdges4 G EW = true) (S : Nat) :
    avoidsEdges (EW.map Prod.fst) S = true ↔ AP4Free G S := by
  unfold checkEdges4 at hE
  simp only [Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨hsub, hcov⟩ := hE
  unfold avoidsEdges AP4Free IsAP4
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro hall ⟨a, g, h1, h2, h3, h4, h5, h6, ha, hb, hc, hd⟩
    have hmem := (all16_iff _).mp ((all16_iff _).mp hcov a) g
    have hcond : (a != G.mul a g && a != G.mul (G.mul a g) g && a != G.mul (G.mul (G.mul a g) g) g &&
      G.mul a g != G.mul (G.mul a g) g && G.mul a g != G.mul (G.mul (G.mul a g) g) g &&
      G.mul (G.mul a g) g != G.mul (G.mul (G.mul a g) g) g) = true := by
      simp [h1, h2, h3, h4, h5, h6]
    split at hmem
    · have hno := hall _ (mem_of_memBST_ofListBST hmem)
      have hhit := (hitEdge_maskOf4_iff S a _ _ _).mpr ⟨ha, hb, hc, hd⟩
      rw [hno] at hhit; exact Bool.noConfusion hhit
    · rename_i hnc; exact False.elim (hnc (by simpa [Bool.and_eq_true] using hcond))
  · intro hfree e he
    rw [List.mem_map] at he
    obtain ⟨⟨e', a0, g0⟩, hmem, rfl⟩ := he
    have hcond := hsub (e', a0, g0) hmem
    simp only [bne_iff_ne, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, heq⟩ := hcond
    subst heq
    cases hh : hitEdge S (maskOf4 (mkE16 a0) _ _ _) with
    | false => rfl
    | true =>
      obtain ⟨ha, hb, hc, hd⟩ := (hitEdge_maskOf4_iff S (mkE16 a0) _ _ _).mp hh
      exact False.elim (hfree ⟨mkE16 a0, mkE16 g0, h1, h2, h3, h4, h5, h6, ha, hb, hc, hd⟩)

theorem avoidsEdges4TwoSided_iff {{G : Group16}} {{EW : List (Nat × Nat × Nat × Nat)}}
    (hE : checkEdges4TwoSided G EW = true) (S : Nat) :
    avoidsEdges (EW.map Prod.fst) S = true ↔ AP4TwoSidedFree G S := by
  unfold checkEdges4TwoSided at hE
  simp only [Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨hsub, hcov⟩ := hE
  unfold avoidsEdges AP4TwoSidedFree IsAP4TwoSided
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro hall ⟨a, g, h, h1, h2, h3, h4, h5, h6, ha, hb, hc, hd⟩
    have hmem := (all16_iff _).mp ((all16_iff _).mp ((all16_iff _).mp hcov a) g) h
    have hcond : (a != G.mul (G.mul g a) h && a != G.mul (G.mul g (G.mul (G.mul g a) h)) h &&
      a != G.mul (G.mul g (G.mul (G.mul g (G.mul (G.mul g a) h)) h)) h &&
      G.mul (G.mul g a) h != G.mul (G.mul g (G.mul (G.mul g a) h)) h &&
      G.mul (G.mul g a) h != G.mul (G.mul g (G.mul (G.mul g (G.mul (G.mul g a) h)) h)) h &&
      G.mul (G.mul g (G.mul (G.mul g a) h)) h != G.mul (G.mul g (G.mul (G.mul g (G.mul (G.mul g a) h)) h)) h) = true := by
      simp [h1, h2, h3, h4, h5, h6]
    split at hmem
    · have hno := hall _ (mem_of_memBST_ofListBST hmem)
      have hhit := (hitEdge_maskOf4_iff S a _ _ _).mpr ⟨ha, hb, hc, hd⟩
      rw [hno] at hhit; exact Bool.noConfusion hhit
    · rename_i hnc; exact False.elim (hnc (by simpa [Bool.and_eq_true] using hcond))
  · intro hfree e he
    rw [List.mem_map] at he
    obtain ⟨⟨e', a0, g0, h0⟩, hmem, rfl⟩ := he
    have hcond := hsub (e', a0, g0, h0) hmem
    simp only [bne_iff_ne, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, heq⟩ := hcond
    subst heq
    cases hh : hitEdge S (maskOf4 (mkE16 a0) _ _ _) with
    | false => rfl
    | true =>
      obtain ⟨ha, hb, hc, hd⟩ := (hitEdge_maskOf4_iff S (mkE16 a0) _ _ _).mp hh
      exact False.elim (hfree ⟨mkE16 a0, mkE16 g0, mkE16 h0, h1, h2, h3, h4, h5, h6, ha, hb, hc, hd⟩)

/-! ## 3. Exact 16-Bit Disjoint-Packing + Branch Certificate Verifier (Zero `Classical.choice`) -/

/-- Submask relation `cur ⊆ S` (`∀ i, cur.testBit i = true → S.testBit i = true`). -/
def SubMask (cur S : Nat) : Prop :=
  ∀ i : Nat, cur.testBit i = true → S.testBit i = true

/-- Number of bits `< 16` present in `m` that are ABSENT from `S`. -/
def missCount (S m : Nat) : Nat :=
  ((List.range 16).filter (fun i => m.testBit i && !S.testBit i)).length

private theorem filter_partition_length (L : List Nat) (p q : Nat → Bool) :
    (L.filter (fun i => p i && q i)).length + (L.filter (fun i => p i && !q i)).length =
      (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem filter_length_mono (L : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ L, p i = true → q i = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hxs := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp <;> omega
    | true =>
      have hqx := h x (List.mem_cons_self ..) hp
      simp [hqx]; omega

private theorem filter_disjoint_or_length (L : List Nat) (p q : Nat → Bool)
    (hdisj : ∀ i ∈ L, !(p i && q i) = true) :
    (L.filter (fun i => p i || q i)).length = (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hxs := ih (fun i hi => hdisj i (List.mem_cons_of_mem x hi))
    have hx := hdisj x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

theorem popcount_add_missCount (S avail : Nat) :
    popcount16 (S &&& avail) + missCount S avail = popcount16 avail := by
  unfold popcount16 missCount
  have h1 : (List.range 16).filter (fun i => (S &&& avail).testBit i) =
      (List.range 16).filter (fun i => avail.testBit i && S.testBit i) := by
    congr 1; funext i; rw [Nat.testBit_and, Bool.and_comm]
  rw [h1]
  exact filter_partition_length (List.range 16) (fun i => avail.testBit i) (fun i => S.testBit i)

theorem missCount_mono (S m1 m2 : Nat) (h : SubMask m1 m2) :
    missCount S m1 ≤ missCount S m2 := by
  unfold missCount
  apply filter_length_mono
  intro i _ hi
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨h i hi.1, hi.2⟩

theorem missCount_disjoint_or (S m1 m2 : Nat) (hdisj : (m1 &&& m2) = 0) :
    missCount S (m1 ||| m2) = missCount S m1 + missCount S m2 := by
  unfold missCount
  have heq : (List.range 16).filter (fun i => (m1 ||| m2).testBit i && !S.testBit i) =
      (List.range 16).filter (fun i => (m1.testBit i && !S.testBit i) || (m2.testBit i && !S.testBit i)) := by
    congr 1; funext i
    rw [Nat.testBit_or]
    cases m1.testBit i <;> cases m2.testBit i <;> cases S.testBit i <;> rfl
  rw [heq]
  apply filter_disjoint_or_length
  intro i _
  have hbit := congrArg (fun x => x.testBit i) hdisj
  rw [Nat.testBit_and, Nat.zero_testBit] at hbit
  cases hm1 : m1.testBit i <;> cases hm2 : m2.testBit i <;> simp [hm1, hm2] at hbit ⊢

theorem missCount_edge_pos {{S avail cur e : Nat}}
    (h16 : ∀ i, e.testBit i = true → i < 16)
    (heSub : (e &&& (cur ||| avail)) = e)
    (hcurS : SubMask cur S)
    (hno : hitEdge S e = false) :
    1 ≤ missCount S (e &&& avail) := by
  unfold missCount
  cases hlen : ((List.range 16).filter (fun i => (e &&& avail).testBit i && !S.testBit i)).length with
  | succ _ => omega
  | zero =>
    exfalso
    have hnil : (List.range 16).filter (fun i => (e &&& avail).testBit i && !S.testBit i) = [] :=
      List.eq_nil_of_length_eq_zero hlen
    have hhit : hitEdge S e = true := by
      unfold hitEdge
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hei : e.testBit i with
      | false => simp
      | true =>
        simp only [Bool.and_true]
        have hi16 : i < 16 := h16 i hei
        have hca := congrArg (fun x => x.testBit i) heSub
        rw [Nat.testBit_and, Nat.testBit_or, hei, Bool.true_and] at hca
        cases hci : cur.testBit i with
        | true => exact hcurS i hci
        | false =>
          rw [hci, Bool.false_or] at hca
          cases hSi : S.testBit i with
          | true => rfl
          | false =>
            have hmem : i ∈ (List.range 16).filter (fun j => (e &&& avail).testBit j && !S.testBit j) := by
              rw [List.mem_filter]
              exact ⟨List.mem_range.mpr hi16, by rw [Nat.testBit_and, hei, hca, hSi]; rfl⟩
            rw [hnil] at hmem
            cases hmem
    rw [hhit] at hno
    exact Bool.noConfusion hno

/-- Certificate proving no `E`-free subset can select `need` bits from `avail` given `cur`. -/
inductive UpperCert where
  | count
  | hit (e : Nat)
  | pack (es : List Nat)
  | split (v : Nat) (cIn cOut : UpperCert)

def checkPack (T : NatBST) (avail cur used : Nat) : List Nat → Bool
  | [] => true
  | e :: es =>
      let rem := e &&& avail
      memBST e T &&
      ((e &&& (cur ||| avail)) == e) &&
      ((rem &&& used) == 0) &&
      checkPack T avail cur (used ||| rem) es

def checkUpperCert (T : NatBST) (avail cur need : Nat) : UpperCert → Bool
  | .count => decide (popcount16 avail < need)
  | .hit e => memBST e T && hitEdge cur e
  | .pack es =>
      decide (es.length ≤ popcount16 avail) &&
      decide (popcount16 avail - es.length < need) &&
      checkPack T avail cur 0 es
  | .split v cIn cOut =>
      decide (v < 16) && avail.testBit v && (need != 0) &&
      let av2 := avail ^^^ (1 <<< v)
      checkUpperCert T av2 (cur ||| (1 <<< v)) (need - 1) cIn &&
      checkUpperCert T av2 cur need cOut

theorem checkPack_sound {{E : List Nat}} {{avail cur S : Nat}}
    (h16ca : ∀ i, (cur ||| avail).testBit i = true → i < 16)
    (hcurS : SubMask cur S)
    (hS : avoidsEdges E S = true) :
    ∀ (es : List Nat) (used : Nat),
      SubMask used avail →
      checkPack (ofListBST E) avail cur used es = true →
      missCount S used + es.length ≤ missCount S avail
  | [], used, hsub, _ => by
      simp only [List.length_nil, Nat.add_zero]
      exact missCount_mono S used avail hsub
  | e :: es, used, hsub, hchk => by
      simp only [checkPack, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hmem, heSub⟩, hdisj⟩, hrest⟩ := hchk
      have heIn : e ∈ E := mem_of_memBST_ofListBST hmem
      have hno : hitEdge S e = false := by
        unfold avoidsEdges at hS
        have := (List.all_eq_true.mp hS) e heIn
        simpa using this
      have he16 : ∀ i, e.testBit i = true → i < 16 := by
        intro i hei
        have h := congrArg (fun x => x.testBit i) heSub
        rw [Nat.testBit_and, hei, Bool.true_and] at h
        exact h16ca i h
      have hpos : 1 ≤ missCount S (e &&& avail) := missCount_edge_pos he16 heSub hcurS hno
      have hsub' : SubMask (used ||| (e &&& avail)) avail := by
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        cases hi with
        | inl h1 => exact hsub i h1
        | inr h2 => rw [Nat.testBit_and, Bool.and_eq_true] at h2; exact h2.2
      have hrec := checkPack_sound h16ca hcurS hS es (used ||| (e &&& avail)) hsub' hrest
      have hdisj' : (used &&& (e &&& avail)) = 0 := by
        rw [Nat.and_comm]; exact hdisj
      rw [missCount_disjoint_or S used (e &&& avail) hdisj'] at hrec
      simp only [List.length_cons]
      omega

private theorem popcount_split_bit (S avail v : Nat) (hv16 : v < 16) (hav : avail.testBit v = true) :
    popcount16 (S &&& avail) =
      (if S.testBit v then 1 else 0) + popcount16 (S &&& (avail ^^^ (1 <<< v))) := by
  unfold popcount16
  have hgen : ∀ n : Nat,
      ((List.range n).filter (fun i => (S &&& avail).testBit i)).length =
        (if v < n && S.testBit v then 1 else 0) +
        ((List.range n).filter (fun i => (S &&& (avail ^^^ (1 <<< v))).testBit i)).length := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hkv : k = v
      · subst hkv
        have hb1 : (S &&& avail).testBit k = S.testBit k := by rw [Nat.testBit_and, hav, Bool.and_true]
        have hb2 : (S &&& (avail ^^^ (1 <<< k))).testBit k = false := by
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          simp [hav]
        have hlt1 : decide (k < k) = false := decide_eq_false (Nat.lt_irrefl k)
        have hlt2 : decide (k < k + 1) = true := decide_eq_true (Nat.lt_succ_self k)
        rw [hb1, hb2, hlt1, hlt2]
        cases S.testBit k <;> simp <;> omega
      · have hb : (S &&& (avail ^^^ (1 <<< v))).testBit k = (S &&& avail).testBit k := by
          rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          have hne : decide (v = k) = false := decide_eq_false (Ne.symm hkv)
          simp [hne]
        have hiff : decide (v < k + 1) = decide (v < k) := by
          by_cases hvk : v < k
          · rw [decide_eq_true hvk, decide_eq_true (by omega)]
          · rw [decide_eq_false hvk, decide_eq_false (by omega)]
        rw [hb, hiff]
        cases (S &&& avail).testBit k <;> simp <;> omega
  have h16 := hgen 16
  simpa [hv16] using h16

theorem checkUpperCert_sound {{E : List Nat}} {{S : Nat}} (hS : avoidsEdges E S = true) :
    ∀ (c : UpperCert) (avail cur need : Nat),
      (∀ i, (cur ||| avail).testBit i = true → i < 16) →
      SubMask cur S →
      checkUpperCert (ofListBST E) avail cur need c = true →
      popcount16 (S &&& avail) < need
  | .count, avail, _, need, _, _, hchk => by
      simp only [checkUpperCert, decide_eq_true_eq] at hchk
      have hle := popcount_add_missCount S avail
      omega
  | .hit e, _, cur, _, _, hcurS, hchk => by
      exfalso
      simp only [checkUpperCert, Bool.and_eq_true] at hchk
      have heIn : e ∈ E := mem_of_memBST_ofListBST hchk.1
      have hhitS : hitEdge S e = true := by
        unfold hitEdge
        apply beq_iff_eq.mpr
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases hei : e.testBit i with
        | false => simp
        | true =>
          simp only [Bool.and_true]
          exact hcurS i (testBit_of_hitEdge hchk.2 hei)
      unfold avoidsEdges at hS
      have hno := (List.all_eq_true.mp hS) e heIn
      rw [hhitS] at hno; exact Bool.noConfusion hno
  | .pack es, avail, cur, need, h16ca, hcurS, hchk => by
      simp only [checkUpperCert, Bool.and_eq_true] at hchk
      have hle : es.length ≤ popcount16 avail := of_decide_eq_true hchk.1.1
      have hlt : popcount16 avail - es.length < need := of_decide_eq_true hchk.1.2
      have hpk := hchk.2
      have hsub0 : SubMask 0 avail := fun i hi => by simp at hi
      have hmc := checkPack_sound h16ca hcurS hS es 0 hsub0 hpk
      have h0 : missCount S 0 = 0 := by unfold missCount; simp
      rw [h0, Nat.zero_add] at hmc
      have hpart := popcount_add_missCount S avail
      omega
  | .split v cIn cOut, avail, cur, need, h16ca, hcurS, hchk => by
      simp only [checkUpperCert, Bool.and_eq_true] at hchk
      have hv16 : v < 16 := of_decide_eq_true hchk.1.1.1
      have hav : avail.testBit v = true := hchk.1.1.2
      have hneed : need ≠ 0 := bne_iff_ne.mp hchk.1.2
      have hcIn := hchk.2.1
      have hcOut := hchk.2.2
      have h16in : ∀ i, ((cur ||| (1 <<< v)) ||| (avail ^^^ (1 <<< v))).testBit i = true → i < 16 := by
        intro i hi
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
        by_cases hvi : v = i
        · subst hvi; exact hv16
        · have hne : decide (v = i) = false := decide_eq_false hvi
          simp only [hne, Bool.or_false, Bool.xor_false] at hi
          exact h16ca i (by rw [Nat.testBit_or]; exact hi)
      have h16out : ∀ i, (cur ||| (avail ^^^ (1 <<< v))).testBit i = true → i < 16 := by
        intro i hi
        rw [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
        by_cases hvi : v = i
        · subst hvi; exact hv16
        · have hne : decide (v = i) = false := decide_eq_false hvi
          simp only [hne, Bool.xor_false] at hi
          exact h16ca i (by rw [Nat.testBit_or]; exact hi)
      rw [popcount_split_bit S avail v hv16 hav]
      cases hSv : S.testBit v with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact checkUpperCert_sound hS cOut (avail ^^^ (1 <<< v)) cur need h16out hcurS hcOut
      | true =>
        simp only [↓reduceIte]
        have hcurS1 : SubMask (cur ||| (1 <<< v)) S := by
          intro i hi
          rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
          cases hi with
          | inl h1 => exact hcurS i h1
          | inr h2 => subst h2; exact hSv
        have hrec := checkUpperCert_sound hS cIn (avail ^^^ (1 <<< v)) (cur ||| (1 <<< v)) (need - 1) h16in hcurS1 hcIn
        omega

def checkUpper (E : List Nat) (m : Nat) (c : UpperCert) : Bool :=
  checkUpperCert (ofListBST E) 65535 0 (m + 1) c

theorem checkUpper_sound (E : List Nat) (m : Nat) (c : UpperCert) (h : checkUpper E m c = true) :
    ∀ S : Nat, avoidsEdges E S = true → popcount16 S ≤ m := by
  intro S hS
  have h16 : ∀ i, (0 ||| 65535).testBit i = true → i < 16 := by
    intro i hi
    by_cases hlt : i < 16
    · exact hlt
    · exfalso
      have hge : 16 ≤ i := by omega
      have hdiv : 65535 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
        have hpow : 65536 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
          exact Nat.le_trans (by decide : 65536 ≤ 2 ^ 16) this
        omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hi
  have hsub0 : SubMask 0 S := fun i hi => by simp at hi
  have hlt := checkUpperCert_sound hS c 65535 0 (m + 1) h16 hsub0 h
  have hmask : popcount16 (S &&& 65535) = popcount16 S := by
    unfold popcount16
    congr 1; apply List.filter_congr
    intro i hi
    have hi16 : i < 16 := List.mem_range.mp hi
    have h65 : (65535 : Nat).testBit i = true :=
      (by decide : ∀ x : Fin 16, (65535 : Nat).testBit x.val = true) ⟨i, hi16⟩
    rw [Nat.testBit_and, h65, Bool.and_true]
  rw [hmask] at hlt
  omega

def isAbelian (G : Group16) : Bool :=
  all16 (fun x => all16 (fun y => G.mul x y == G.mul y x))

theorem exactAlpha4TwoSided_of_abelian (G : Group16) (m : Nat)
    (hG : G.IsGroup) (hab : isAbelian G = true) (h4 : ExactAlpha4 G m) :
    ExactAlpha4TwoSided G m := by
  have hcomm : ∀ x y : E16, G.mul x y = G.mul y x := fun x y =>
    beq_iff_eq.mp ((all16_iff _).mp ((all16_iff _).mp hab x) y)
  have hstep : ∀ g x h : E16, G.mul (G.mul g x) h = G.mul x (G.mul g h) := by
    intro g x h
    rw [hcomm g x, hG.2.1 x g h]
  have hiff : ∀ S : Nat, AP4TwoSidedFree G S ↔ AP4Free G S := by
    intro S
    unfold AP4TwoSidedFree AP4Free IsAP4TwoSided IsAP4
    constructor
    · intro h2 ⟨a, g, h1, h2', h3, h4', h5, h6, ha, hb, hc, hd⟩
      apply h2
      refine ⟨a, e0, g, ?_, ?_, ?_, ?_, ?_, ?_, ha, ?_, ?_, ?_⟩ <;>
        simp only [(hG.1 _).1] <;> assumption
    · intro h1 ⟨a, g, h, h1', h2', h3, h4', h5, h6, ha, hb, hc, hd⟩
      apply h1
      let x := G.mul g h
      have e1 : G.mul (G.mul g a) h = G.mul a x := hstep g a h
      have e2 : G.mul (G.mul g (G.mul (G.mul g a) h)) h = G.mul (G.mul a x) x := by
        rw [e1]; exact hstep g (G.mul a x) h
      have e3 : G.mul (G.mul g (G.mul (G.mul g (G.mul (G.mul g a) h)) h)) h = G.mul (G.mul (G.mul a x) x) x := by
        rw [e2]; exact hstep g (G.mul (G.mul a x) x) h
      refine ⟨a, x, ?_, ?_, ?_, ?_, ?_, ?_, ha, ?_, ?_, ?_⟩
      · rwa [← e1]
      · rwa [← e2]
      · rwa [← e3]
      · rwa [← e2, ← e1]
      · rwa [← e3, ← e1]
      · rwa [← e3, ← e2]
      · rwa [← e1]
      · rwa [← e2]
      · rwa [← e3]
  exact ⟨let ⟨w, hw, hpc⟩ := h4.1; ⟨w, (hiff w).mpr hw, hpc⟩,
         fun S hS => h4.2 S ((hiff S).mp hS)⟩

theorem exactAlpha3_of_cert (G : Group16) (EW : List (Nat × Nat × Nat)) (m w : Nat) (c : UpperCert)
    (hE : checkEdges3 G EW = true)
    (hw : avoidsEdges (EW.map Prod.fst) w = true ∧ popcount16 w = m)
    (hup : checkUpper (EW.map Prod.fst) m c = true) : ExactAlpha3 G m :=
  ⟨⟨w, (avoidsEdges3_iff hE w).mp hw.1, hw.2⟩,
   fun S hS => checkUpper_sound (EW.map Prod.fst) m c hup S ((avoidsEdges3_iff hE S).mpr hS)⟩

theorem exactAlpha4_of_cert (G : Group16) (EW : List (Nat × Nat × Nat)) (m w : Nat) (c : UpperCert)
    (hE : checkEdges4 G EW = true)
    (hw : avoidsEdges (EW.map Prod.fst) w = true ∧ popcount16 w = m)
    (hup : checkUpper (EW.map Prod.fst) m c = true) : ExactAlpha4 G m :=
  ⟨⟨w, (avoidsEdges4_iff hE w).mp hw.1, hw.2⟩,
   fun S hS => checkUpper_sound (EW.map Prod.fst) m c hup S ((avoidsEdges4_iff hE S).mpr hS)⟩

theorem exactAlpha4TwoSided_of_cert (G : Group16) (EW : List (Nat × Nat × Nat × Nat)) (m w : Nat) (c : UpperCert)
    (hE : checkEdges4TwoSided G EW = true)
    (hw : avoidsEdges (EW.map Prod.fst) w = true ∧ popcount16 w = m)
    (hup : checkUpper (EW.map Prod.fst) m c = true) : ExactAlpha4TwoSided G m :=
  ⟨⟨w, (avoidsEdges4TwoSided_iff hE w).mp hw.1, hw.2⟩,
   fun S hS => checkUpper_sound (EW.map Prod.fst) m c hup S ((avoidsEdges4TwoSided_iff hE S).mpr hS)⟩

/-! ## 4. Explicit Multiplication Tables for ALL 14 Isomorphism Classes of Order 16 -/

{chr(10).join(defs)}

def all14Groups : List Group16 := [{all_list}]

/-! ## 5. Group-Axiom & Pairwise Non-Isomorphism Certificates (All 14 Groups, 91 Pairs) -/

{chr(10).join(isgroup_blocks)}

theorem all14_are_groups : ∀ G ∈ all14Groups, G.IsGroup := by
  intro G hG
  simp only [all14Groups, List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isGroup_G_C16
  · exact isGroup_G_C4xC4
  · exact isGroup_G_C8xC2
  · exact isGroup_G_C4xC2sq
  · exact isGroup_G_C2pow4
  · exact isGroup_G_D16
  · exact isGroup_G_SD16
  · exact isGroup_G_M16
  · exact isGroup_G_Q16
  · exact isGroup_G_C4semiC4
  · exact isGroup_G_D8xC2
  · exact isGroup_G_Q8xC2
  · exact isGroup_G_Pauli
  · exact isGroup_G_C4xC2semiC2

/-- All 14 invariant signatures are pairwise distinct (certifies all `C(14, 2) = 91` non-isomorphisms!). -/
theorem all14_sigs_nodup : (all14Groups.map invSignature).Nodup := by decide

private theorem nodup_getElem_inj {{α : Type}} :
    ∀ {{L : List α}}, L.Nodup → ∀ {{i j : Nat}} (hi : i < L.length) (hj : j < L.length),
      L[i] = L[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnod, 0, 0, _, _, _ => rfl
  | x :: xs, hnod, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnod
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    exact False.elim (hnod.1 (heq ▸ hmem))
  | x :: xs, hnod, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnod
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    exact False.elim (hnod.1 (heq.symm ▸ hmem))
  | _ :: xs, hnod, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnod
    exact congrArg Nat.succ (nodup_getElem_inj hnod.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem all14_pairwise_noniso :
    ∀ (i j : Fin 14), i ≠ j →
      ¬ Nonempty (GroupIso (all14Groups[i.val]) (all14Groups[j.val])) := by
  intro i j hij ⟨φ⟩
  have hGi : (all14Groups[i.val]).IsGroup := all14_are_groups _ (List.getElem_mem _)
  have hGj : (all14Groups[j.val]).IsGroup := all14_are_groups _ (List.getElem_mem _)
  have hsig : invSignature (all14Groups[i.val]) = invSignature (all14Groups[j.val]) :=
    (φ.map_invSignature hGi hGj).symm
  have hlen : (all14Groups.map invSignature).length = 14 := rfl
  have heq : (all14Groups.map invSignature)[i.val]'(by omega) =
      (all14Groups.map invSignature)[j.val]'(by omega) := by
    simp only [List.getElem_map]
    exact hsig
  exact hij (Fin.ext (nodup_getElem_inj all14_sigs_nodup (by omega) (by omega) heq))

/-! ## 6. Headline Isospectral Non-Abelian Splitting Theorems (Minimal Group Order 16) -/

/-- O(n log n) BST-based `Nodup` checker in the Lean kernel (avoids O(n^2) `decide` heartbeats). -/
def checkNodupBSTAux (L : List Nat) (t : NatBST) : Bool :=
  match L with
  | [] => true
  | x :: xs => !memBST x t && checkNodupBSTAux xs (insertBST x t)

def checkNodupBST (L : List Nat) : Bool := checkNodupBSTAux L .leaf

private theorem memBST_insert_self (x : Nat) (t : NatBST) :
    memBST x (insertBST x t) = true := by
  induction t with
  | leaf => simp [insertBST, memBST]
  | node v l r ihl ihr =>
    simp only [insertBST]
    by_cases hxv : x = v
    · subst hxv; simp [memBST]
    · have hb : (x == v) = false := beq_false_of_ne hxv
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : x < v
      · simp only [hlt, ↓reduceIte, memBST, hb, Bool.false_eq_true]; exact ihl
      · simp only [hlt, ↓reduceIte, memBST, hb, Bool.false_eq_true]; exact ihr

private theorem memBST_insert_mono (x y : Nat) (t : NatBST) (h : memBST x t = true) :
    memBST x (insertBST y t) = true := by
  induction t with
  | leaf => cases h
  | node v l r ihl ihr =>
    simp only [insertBST]
    by_cases hyv : y = v
    · subst hyv; simp only [beq_self_eq_true, ↓reduceIte]; exact h
    · have hbyv : (y == v) = false := beq_false_of_ne hyv
      simp only [hbyv, Bool.false_eq_true, ↓reduceIte]
      simp only [memBST] at h
      by_cases hxv : x = v
      · subst hxv
        by_cases hyl : y < x <;> simp [hyl, memBST]
      · have hbxv : (x == v) = false := beq_false_of_ne hxv
        simp only [hbxv, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hyl : y < v
        · simp only [hyl, ↓reduceIte, memBST, hbxv, Bool.false_eq_true]
          by_cases hxl : x < v
          · simp only [hxl, ↓reduceIte] at h ⊢; exact ihl h
          · simp only [hxl, ↓reduceIte] at h ⊢; exact h
        · simp only [hyl, ↓reduceIte, memBST, hbxv, Bool.false_eq_true]
          by_cases hxl : x < v
          · simp only [hxl, ↓reduceIte] at h ⊢; exact h
          · simp only [hxl, ↓reduceIte] at h ⊢; exact ihr h

private theorem checkNodupBSTAux_sound :
    ∀ (L : List Nat) (t : NatBST),
      checkNodupBSTAux L t = true →
      L.Nodup ∧ (∀ y ∈ L, memBST y t = false)
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | x :: xs, t, h => by
    simp only [checkNodupBSTAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hx, hxs⟩ := checkNodupBSTAux_sound xs (insertBST x t) h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, hx⟩, ?_⟩
    · intro hmem
      have h1 := hxs x hmem
      rw [memBST_insert_self x t] at h1
      exact Bool.noConfusion h1
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact h.1
      · cases hyt' : memBST y t with
        | false => rfl
        | true =>
          have h1 := hxs y hyt
          rw [memBST_insert_mono y x t hyt'] at h1
          exact Bool.noConfusion h1

theorem nodup_of_checkNodupBST {{L : List Nat}} (h : checkNodupBST L = true) : L.Nodup :=
  (checkNodupBSTAux_sound L .leaf h).1

/-- Exact element-order profile tuple `(n_1, n_2, n_4, n_8, n_16)`. -/
def orderProfile (G : Group16) : List Nat :=
  [orderCount G 1, orderCount G 2, orderCount G 4, orderCount G 8, orderCount G 16]

theorem orderProfile_G_Pauli : orderProfile G_Pauli = [1, 7, 8, 0, 0] := rfl
theorem orderProfile_G_C4xC2sq : orderProfile G_C4xC2sq = [1, 7, 8, 0, 0] := rfl
theorem orderProfile_G_C4xC2semiC2 : orderProfile G_C4xC2semiC2 = [1, 7, 8, 0, 0] := rfl
theorem orderProfile_G_C4xC4 : orderProfile G_C4xC4 = [1, 3, 12, 0, 0] := rfl
theorem orderProfile_G_C4semiC4 : orderProfile G_C4semiC4 = [1, 3, 12, 0, 0] := rfl
theorem orderProfile_G_Q8xC2 : orderProfile G_Q8xC2 = [1, 3, 12, 0, 0] := rfl
theorem orderProfile_G_M16 : orderProfile G_M16 = [1, 3, 4, 8, 0] := rfl
theorem orderProfile_G_C8xC2 : orderProfile G_C8xC2 = [1, 3, 4, 8, 0] := rfl

end NonAbelianOrder16Atlas
'''

    parta_src = f'''import NonAbelianOrder16Defs

set_option autoImplicit false

namespace NonAbelianOrder16Atlas

/-! ## Exact Extremal Certificates — Part A (5 Abelian + D_16, SD_16, M_16, Q_16) -/
{chr(10).join(thm_blocks_a)}

end NonAbelianOrder16Atlas
'''

    atlas_src = f'''import NonAbelianOrder16Defs
import NonAbelianOrder16PartA

set_option autoImplicit false
set_option maxRecDepth 2000

namespace NonAbelianOrder16Atlas

/-! ## Exact Extremal Certificates — Part B (C_4:C_4, D_8xC_2, Q_8xC_2, Pauli P_1, (C_4xC_2):C_2) -/
{chr(10).join(thm_blocks_b)}

private theorem chk_e4_G_Pauli : checkEdges4 G_Pauli ew4_G_Pauli = true := rfl
private theorem chk_e4_G_C4xC2sq : checkEdges4 G_C4xC2sq ew4_G_C4xC2sq = true := rfl
private theorem chk_e4_G_C4xC2semiC2 : checkEdges4 G_C4xC2semiC2 ew4_G_C4xC2semiC2 = true := rfl
private theorem chk_e3_G_C4xC4 : checkEdges3 G_C4xC4 ew3_G_C4xC4 = true := rfl
private theorem chk_e3_G_C4semiC4 : checkEdges3 G_C4semiC4 ew3_G_C4semiC4 = true := rfl
private theorem chk_e3_G_Q8xC2 : checkEdges3 G_Q8xC2 ew3_G_Q8xC2 = true := rfl
private theorem chk_e4_G_M16 : checkEdges4 G_M16 ew4_G_M16 = true := rfl
private theorem chk_e4_G_C8xC2 : checkEdges4 G_C8xC2 ew4_G_C8xC2 = true := rfl

/-- **HEADLINE THEOREM C.1 (Quantum Pauli Group `P_1 = D_8 * C_4` Isospectral 4-AP Drop):**
    `G_Pauli`, `G_C4xC2sq`, and `G_C4xC2semiC2` are pairwise non-isomorphic groups of order 16
    sharing the EXACT SAME element-order profile `[1, 7, 8, 0, 0]`, the EXACT SAME 3-AP count `64`
    and `α_3 = 8`, and the EXACT SAME 4-AP hyperedge count `16`, YET the quantum Pauli group
    `G_Pauli` drops strictly below both:
      `α_4(G_Pauli) = 10 < 12 = α_4(G_C4xC2sq) = α_4(G_C4xC2semiC2)`! -/
theorem pauli_isospectral_4ap_drop :
    orderProfile G_Pauli = orderProfile G_C4xC2sq ∧
    orderProfile G_Pauli = orderProfile G_C4xC2semiC2 ∧
    e4_G_Pauli.length = 16 ∧ e4_G_Pauli.Nodup ∧ checkEdges4 G_Pauli ew4_G_Pauli = true ∧
    e4_G_C4xC2sq.length = 16 ∧ e4_G_C4xC2sq.Nodup ∧ checkEdges4 G_C4xC2sq ew4_G_C4xC2sq = true ∧
    e4_G_C4xC2semiC2.length = 16 ∧ e4_G_C4xC2semiC2.Nodup ∧ checkEdges4 G_C4xC2semiC2 ew4_G_C4xC2semiC2 = true ∧
    ExactAlpha3 G_Pauli 8 ∧ ExactAlpha3 G_C4xC2sq 8 ∧ ExactAlpha3 G_C4xC2semiC2 8 ∧
    ExactAlpha4 G_Pauli 10 ∧ ExactAlpha4 G_C4xC2sq 12 ∧ ExactAlpha4 G_C4xC2semiC2 12 ∧
    ¬ Nonempty (GroupIso G_Pauli G_C4xC2sq) ∧
    ¬ Nonempty (GroupIso G_Pauli G_C4xC2semiC2) :=
  ⟨orderProfile_G_Pauli.trans orderProfile_G_C4xC2sq.symm,
   orderProfile_G_Pauli.trans orderProfile_G_C4xC2semiC2.symm,
   rfl, nodup_of_checkNodupBST rfl, chk_e4_G_Pauli,
   rfl, nodup_of_checkNodupBST rfl, chk_e4_G_C4xC2sq,
   rfl, nodup_of_checkNodupBST rfl, chk_e4_G_C4xC2semiC2,
   exact_alpha3_G_Pauli, exact_alpha3_G_C4xC2sq, exact_alpha3_G_C4xC2semiC2,
   exact_alpha4_G_Pauli, exact_alpha4_G_C4xC2sq, exact_alpha4_G_C4xC2semiC2,
   nonIso_of_sig_ne isGroup_G_Pauli isGroup_G_C4xC2sq (by decide),
   nonIso_of_sig_ne isGroup_G_Pauli isGroup_G_C4xC2semiC2 (by decide)⟩

/-- **HEADLINE THEOREM C.2 (Opposite-Sign 3-AP Isospectral Lift at Order 16):**
    `G_C4xC4`, `G_C4semiC4`, and `G_Q8xC2` share identical element-order profile `[1, 3, 12, 0, 0]`
    and identical 3-AP hyperedge count `96`, YET non-commutativity STRICTLY INCREASES `α_3`:
      `α_3(G_C4xC4) = 6 < 8 = α_3(G_C4semiC4) = α_3(G_Q8xC2)`! -/
theorem opposite_sign_3ap_isospectral_lift :
    orderProfile G_C4xC4 = orderProfile G_C4semiC4 ∧
    orderProfile G_C4xC4 = orderProfile G_Q8xC2 ∧
    e3_G_C4xC4.length = 96 ∧ e3_G_C4xC4.Nodup ∧ checkEdges3 G_C4xC4 ew3_G_C4xC4 = true ∧
    e3_G_C4semiC4.length = 96 ∧ e3_G_C4semiC4.Nodup ∧ checkEdges3 G_C4semiC4 ew3_G_C4semiC4 = true ∧
    e3_G_Q8xC2.length = 96 ∧ e3_G_Q8xC2.Nodup ∧ checkEdges3 G_Q8xC2 ew3_G_Q8xC2 = true ∧
    ExactAlpha3 G_C4xC4 6 ∧ ExactAlpha3 G_C4semiC4 8 ∧ ExactAlpha3 G_Q8xC2 8 ∧
    ExactAlpha4 G_C4xC4 10 ∧ ExactAlpha4 G_C4semiC4 10 ∧ ExactAlpha4 G_Q8xC2 10 :=
  ⟨orderProfile_G_C4xC4.trans orderProfile_G_C4semiC4.symm,
   orderProfile_G_C4xC4.trans orderProfile_G_Q8xC2.symm,
   rfl, nodup_of_checkNodupBST rfl, chk_e3_G_C4xC4,
   rfl, nodup_of_checkNodupBST rfl, chk_e3_G_C4semiC4,
   rfl, nodup_of_checkNodupBST rfl, chk_e3_G_Q8xC2,
   exact_alpha3_G_C4xC4, exact_alpha3_G_C4semiC4, exact_alpha3_G_Q8xC2,
   exact_alpha4_G_C4xC4, exact_alpha4_G_C4semiC4, exact_alpha4_G_Q8xC2⟩

/-- **HEADLINE THEOREM C.3 (Two-Sided 4-AP Modular Splitting at Order 16):**
    `G_M16` and `G_C8xC2` share identical order profile `[1, 3, 4, 8, 0]` and identical
    1-sided `α_3 = 8, α_4 = 10` (`#4AP = 72`), YET two-sided 4-APs split them strictly:
      `α_4^{{2s}}(G_M16) = 8 < 10 = α_4^{{2s}}(G_C8xC2)`! -/
theorem modular_two_sided_4ap_splitting :
    orderProfile G_M16 = orderProfile G_C8xC2 ∧
    e4_G_M16.length = 72 ∧ e4_G_M16.Nodup ∧ checkEdges4 G_M16 ew4_G_M16 = true ∧
    e4_G_C8xC2.length = 72 ∧ e4_G_C8xC2.Nodup ∧ checkEdges4 G_C8xC2 ew4_G_C8xC2 = true ∧
    ExactAlpha4 G_M16 10 ∧ ExactAlpha4 G_C8xC2 10 ∧
    ExactAlpha4TwoSided G_M16 8 ∧ ExactAlpha4TwoSided G_C8xC2 10 :=
  ⟨orderProfile_G_M16.trans orderProfile_G_C8xC2.symm,
   rfl, nodup_of_checkNodupBST rfl, chk_e4_G_M16,
   rfl, nodup_of_checkNodupBST rfl, chk_e4_G_C8xC2,
   exact_alpha4_G_M16, exact_alpha4_G_C8xC2,
   exact_alpha4_2s_G_M16, exact_alpha4_2s_G_C8xC2⟩

/-- **Negative Tamper Controls:** forged certificates are rejected AND false tighter bounds are impossible. -/
theorem tamper_fake_count_rejected : checkUpper e4_G_Pauli 9 .count = false := rfl
theorem tamper_fake_hit_rejected : checkUpper e4_G_Pauli 9 (.hit 0) = false := rfl
theorem tamper_fake_pack_rejected : checkUpper e4_G_Pauli 9 (.pack [15]) = false := rfl
theorem tamper_pauli_alpha4_9_impossible : ¬ ExactAlpha4 G_Pauli 9 := by
  intro h; obtain ⟨w, hw, hpc⟩ := exact_alpha4_G_Pauli.1; have := h.2 w hw; omega
theorem tamper_c4xc4_alpha3_5_impossible : ¬ ExactAlpha3 G_C4xC4 5 := by
  intro h; obtain ⟨w, hw, hpc⟩ := exact_alpha3_G_C4xC4.1; have := h.2 w hw; omega
theorem tamper_m16_alpha4_2s_7_impossible : ¬ ExactAlpha4TwoSided G_M16 7 := by
  intro h; obtain ⟨w, hw, hpc⟩ := exact_alpha4_2s_G_M16.1; have := h.2 w hw; omega

end NonAbelianOrder16Atlas
'''
    OUT_DEFS.write_text(defs_src, encoding="utf-8")
    OUT_PARTA.write_text(parta_src, encoding="utf-8")
    OUT_ATLAS.write_text(atlas_src, encoding="utf-8")
    print(f"Wrote {OUT_DEFS} ({len(defs_src)} B), {OUT_PARTA} ({len(parta_src)} B), {OUT_ATLAS} ({len(atlas_src)} B)")


if __name__ == "__main__":
    main()
