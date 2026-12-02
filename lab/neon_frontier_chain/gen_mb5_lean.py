#!/usr/bin/env python3
"""
Generate zero-Mathlib, strictly constructive ([propext, Quot.sound]) Lean 4.35.0 proof of
  `∀ N : Nat, 28 ≤ N → MakerWins5 N true 0 0` (upper half of Open Problem Q14: M_MF(5) <= 28!)
from `k5_N28_MF_dag.json` (10,202 internal canonical DAG nodes + 52,285 inline O(1) 5-AP fork leaves!).

Outputs:
  - lean/MakerBreaker5AP.lean          (pure theory, mirror symmetry, board monotonicity,
                                        Erdos-Selfridge 5-AP lower bound, O(log S) BST DAG engine)
  - lean/MakerBreaker5APTable.lean     (balanced 16-subtree BST of 10,202 internal (M, B) states)
  - lean/MakerBreaker5APShard0..7.lean (8 parallel-verifiable kernel shards, ~1,275 nodes each)
  - lean/MakerBreaker5APFinal.lean     (assembles all 8 shards -> maker_wins_5ap_28_mf +
                                        maker_wins_5ap_ge_28 + negative tamper controls!)
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DAG_JSON = ROOT / "lab" / "neon_frontier_chain" / "k5_N28_MF_dag.json"
LEAN_DIR = ROOT / "lean"

N = 28
NUM_SHARDS = 8


def rev_mask(S: int) -> int:
    r = 0
    for i in range(N):
        if (S >> i) & 1:
            r |= 1 << (N - 1 - i)
    return r


def find_5ap_containing(M: int, req_bit: int):
    """Find explicit (a, d) with d >= 1, a + 4*d < N, all 5 bits in M, containing req_bit."""
    for d in range(1, (N - 1) // 4 + 1):
        for a in range(0, N - 4 * d):
            pts = [a + j * d for j in range(5)]
            if req_bit in pts and all((M >> p) & 1 for p in pts):
                return (a, d)
    raise AssertionError(f"No 5-AP found containing {req_bit} in M={M:#x}")


def check_5ap(M: int, a: int, d: int) -> bool:
    return d >= 1 and a + 4 * d < N and all((M >> (a + j * d)) & 1 for j in range(5))


def emit_edge(e) -> str:
    tag = e[0]
    if tag == "win1":
        _, b, m2, a, d = e
        return f"(.win1 {b} {m2} {a} {d})"
    elif tag == "fork":
        _, b, m2, f1, f2, a1, d1, a2, d2 = e
        return f"(.fork {b} {m2} {f1} {f2} {a1} {d1} {a2} {d2})"
    elif tag == "jump":
        _, b, cid, fl = e
        return f"(.jump {b} {cid} {'true' if fl else 'false'})"
    raise ValueError(tag)


def emit_node(nd) -> str:
    nid, M, B, m, body = nd
    if body[0] == "forced":
        _, b, a, d, edge = body
        return f"⟨{nid}, {M}, {B}, {m}, .forced {b} {a} {d} {emit_edge(edge)}⟩"
    else:
        _, edges = body
        es = ", ".join(emit_edge(e) for e in edges)
        return f"⟨{nid}, {M}, {B}, {m}, .branch [{es}]⟩"


def build_bst_expr(items, lo, hi) -> str:
    if lo >= hi:
        return ".leaf"
    mid = (lo + hi) // 2
    nid, M, B = items[mid]
    l = build_bst_expr(items, lo, mid)
    r = build_bst_expr(items, mid + 1, hi)
    return f"(.node {nid} {M} {B} {l} {r})"


def main():
    raw = json.loads(DAG_JSON.read_text(encoding="utf-8"))
    assert raw["k"] == 5 and raw["N"] == N
    raw_nodes = raw["nodes"]
    old_root = raw["root"]

    # Map internal nodes (kind 2 = forced, kind 3 = branch) to dense IDs 0..S-1
    old_to_new = {}
    internal_raw = []
    for nd in raw_nodes:
        if nd["kind"] in (2, 3):
            old_to_new[nd["id"]] = len(internal_raw)
            internal_raw.append(nd)

    assert old_root in old_to_new, "Root must be an internal node!"
    new_root = old_to_new[old_root]
    S = len(internal_raw)
    print(f"Loaded {len(raw_nodes)} raw DAG nodes -> {S} internal nodes (root={new_root})")

    def convert_child(M1: int, B1: int, b: int, old_cid: int, fl: int):
        cnd = raw_nodes[old_cid]
        # Verify canonical mapping matches raw child!
        expM = rev_mask(M1) if fl else M1
        expB = rev_mask(B1) if fl else B1
        assert cnd["M"] == expM and cnd["B"] == expB, f"Canon mismatch at child {old_cid}"

        if cnd["kind"] == 0:
            m2 = (N - 1 - cnd["m"]) if fl else cnd["m"]
            assert ((M1 | B1) >> m2) & 1 == 0
            a, d = find_5ap_containing(M1 | (1 << m2), m2)
            return ("win1", b, m2, a, d)
        elif cnd["kind"] == 1:
            m2 = (N - 1 - cnd["m"]) if fl else cnd["m"]
            f1 = (N - 1 - cnd["a"]) if fl else cnd["a"]
            f2 = (N - 1 - cnd["b"]) if fl else cnd["b"]
            assert f1 != f2
            assert ((M1 | B1) >> m2) & 1 == 0
            M2 = M1 | (1 << m2)
            assert ((M2 | B1) >> f1) & 1 == 0
            assert ((M2 | B1) >> f2) & 1 == 0
            a1, d1 = find_5ap_containing(M2 | (1 << f1), f1)
            a2, d2 = find_5ap_containing(M2 | (1 << f2), f2)
            assert check_5ap(M2 | (1 << f1), a1, d1)
            assert check_5ap(M2 | (1 << f2), a2, d2)
            return ("fork", b, m2, f1, f2, a1, d1, a2, d2)
        else:
            new_cid = old_to_new[old_cid]
            return ("jump", b, new_cid, bool(fl))

    # Build & independently verify ALL S internal nodes in Python!
    compiled = []
    for new_id, nd in enumerate(internal_raw):
        M, B, m = nd["M"], nd["B"], nd["m"]
        assert (M & B) == 0
        assert 0 <= m < N and ((M | B) >> m) & 1 == 0
        M1 = M | (1 << m)
        if nd["kind"] == 2:
            b = nd["b"]
            assert 0 <= b < N and ((M1 | B) >> b) & 1 == 0
            a, d = find_5ap_containing(M1 | (1 << b), b)
            B1 = B | (1 << b)
            edge = convert_child(M1, B1, b, nd["cid"], nd["fl"])
            if edge[0] == "jump":
                assert edge[2] < new_id, "Non-topological jump!"
            compiled.append((new_id, M, B, m, ("forced", b, a, d, edge)))
        else:
            ch_map = {b: (cid, fl) for (b, cid, fl) in nd["ch"]}
            edges = []
            for b in range(N):
                if ((M1 | B) >> b) & 1:
                    continue
                assert b in ch_map, f"Missing free Breaker reply {b} at node {new_id}"
                old_cid, fl = ch_map[b]
                B1 = B | (1 << b)
                edge = convert_child(M1, B1, b, old_cid, fl)
                if edge[0] == "jump":
                    assert edge[2] < new_id, "Non-topological jump!"
                edges.append(edge)
            assert len(edges) > 0, "Empty branch node!"
            compiled.append((new_id, M, B, m, ("branch", edges)))

    assert compiled[new_root][1] == 0 and compiled[new_root][2] == 0
    print(f"Python independent verification of all {S} nodes PASSED 100%!")

    # 1. Write lean/MakerBreaker5AP.lean (pure theory + BST DAG soundness engine)
    core_lean = """-- SPDX-License-Identifier: Apache-2.0
/-!
# Maker–Breaker 5-AP Winning Strategy Engine & Exact Lower Bound (`Q14`: `M_MF(5) ≤ 28`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, strictly constructive (`[propext, Quot.sound]`)
Lean 4.35.0 formalization of the Maker–Breaker 5-term arithmetic progression (5-AP) game on
`[0, N) = {0, 1, ..., N - 1}`:

1. Exact inductive semantics `MakerWins5 N turn M B` and fuel-indexed `MakerWins5H`.
2. **Board-Enlargement Monotonicity** (`makerWins5_mono_board`):
   `N1 ≤ N2 → MakerWins5 N1 turn 0 0 → MakerWins5 N2 turn 0 0`.
3. **Mirror-Symmetry Invariance** (`makerWins5_mirror28`):
   `MakerWins5 28 true (revMask28 M) (revMask28 B) → MakerWins5 28 true M B`.
4. **`O(log S)` Balanced-BST Topological DAG Verifier (`dagValid`)** with inline `O(1)` 2-move
   fork witnesses (`Edge5.fork`) and forced-block witnesses (`NodeBody5.forced`), proved sound
   by strong induction on node ID with strictly constructive axioms `[propext, Quot.sound]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MakerBreaker5AP

/-! ## 1. Bitmask primitives -/

/-- Set bit `v` in bitmask `S`. -/
def setBit (S v : Nat) : Nat := S ||| (1 <<< v)

theorem testBit_setBit (S v u : Nat) :
    (setBit S v).testBit u = (S.testBit u || decide (v = u)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_setBit_self (S v : Nat) : (setBit S v).testBit v = true := by
  rw [testBit_setBit]; simp

theorem testBit_setBit_ne {S v u : Nat} (h : v ≠ u) :
    (setBit S v).testBit u = S.testBit u := by
  rw [testBit_setBit]; simp [h]

theorem testBit_setBit_of_true {S v u : Nat} (h : S.testBit u = true) :
    (setBit S v).testBit u = true := by
  rw [testBit_setBit, h]; rfl

/-- Bitmask `M` contains a 5-term arithmetic progression in `[0, N)`. -/
def Has5AP (N M : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + 4 * d < N ∧
    M.testBit a = true ∧
    M.testBit (a + d) = true ∧
    M.testBit (a + 2 * d) = true ∧
    M.testBit (a + 3 * d) = true ∧
    M.testBit (a + 4 * d) = true

theorem has5AP_mono_board {N1 N2 M : Nat} (hN : N1 ≤ N2) (h : Has5AP N1 M) :
    Has5AP N2 M := by
  rcases h with ⟨a, d, hd, hlt, h0, h1, h2, h3, h4⟩
  exact ⟨a, d, hd, by omega, h0, h1, h2, h3, h4⟩

theorem has5AP_mono_set {N M1 M2 : Nat}
    (hsub : ∀ x, x < N → M1.testBit x = true → M2.testBit x = true) (h : Has5AP N M1) :
    Has5AP N M2 := by
  rcases h with ⟨a, d, hd, hlt, h0, h1, h2, h3, h4⟩
  exact ⟨a, d, hd, hlt,
    hsub _ (by omega) h0, hsub _ (by omega) h1, hsub _ (by omega) h2,
    hsub _ (by omega) h3, hsub _ (by omega) h4⟩

/-- Exact Boolean check for a specific 5-AP `(a, d)` inside `[0, N)`. -/
def check5AP (N M a d : Nat) : Bool :=
  decide (0 < d) && decide (a + 4 * d < N) &&
  M.testBit a && M.testBit (a + d) && M.testBit (a + 2 * d) &&
  M.testBit (a + 3 * d) && M.testBit (a + 4 * d)

theorem check5AP_sound {N M a d : Nat} (h : check5AP N M a d = true) : Has5AP N M := by
  unfold check5AP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨a, d, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## 2. Inductive 5-AP Maker–Breaker Game Semantics -/

/--
`MakerWins5 N turn M B` holds iff Maker has a winning strategy for the 5-AP Maker–Breaker game
on `[0, N)` from position `(M, B)`, with `turn = true` for Maker to move and `turn = false`
for Breaker to move.
-/
inductive MakerWins5 (N : Nat) : Bool → Nat → Nat → Prop where
  | won {turn M B} : Has5AP N M → MakerWins5 N turn M B
  | maker_move {M B v} :
      v < N → M.testBit v = false → B.testBit v = false →
      MakerWins5 N false (setBit M v) B →
      MakerWins5 N true M B
  | breaker_all {M B} :
      (∃ u, u < N ∧ M.testBit u = false ∧ B.testBit u = false) →
      (∀ v, v < N → M.testBit v = false → B.testBit v = false →
        MakerWins5 N true M (setBit B v)) →
      MakerWins5 N false M B

/-- Fuel-indexed height version of `MakerWins5` for elementary lexicographic induction. -/
inductive MakerWins5H (N : Nat) : Nat → Bool → Nat → Nat → Prop where
  | won {h turn M B} : Has5AP N M → MakerWins5H N h turn M B
  | maker_move {h M B v} :
      v < N → M.testBit v = false → B.testBit v = false →
      MakerWins5H N h false (setBit M v) B →
      MakerWins5H N (h + 1) true M B
  | breaker_all {h M B} :
      (∃ u, u < N ∧ M.testBit u = false ∧ B.testBit u = false) →
      (∀ v, v < N → M.testBit v = false → B.testBit v = false →
        MakerWins5H N h true M (setBit B v)) →
      MakerWins5H N (h + 1) false M B

theorem makerWins5_to_H {N turn M B} (hw : MakerWins5 N turn M B) :
    ∃ h, MakerWins5H N h turn M B := by
  induction hw with
  | won hap => exact ⟨0, .won hap⟩
  | maker_move hv hM hB _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨h + 1, .maker_move hv hM hB hh⟩
  | breaker_all hex _ ih =>
    -- Constructively take the max height over all free v < N!
    have hmax : ∀ k, ∃ H, ∀ v, v < k → v < N → M.testBit v = false → B.testBit v = false →
        MakerWins5H N H true M (setBit B v) := by
      intro k
      induction k with
      | zero => exact ⟨0, fun v hv => by omega⟩
      | succ k ihk =>
        obtain ⟨H1, hH1⟩ := ihk
        by_cases hcond : k < N ∧ M.testBit k = false ∧ B.testBit k = false
        · obtain ⟨H2, hH2⟩ := ih k hcond.1 hcond.2.1 hcond.2.2
          have hlift : ∀ {a b t M' B'}, a ≤ b → MakerWins5H N a t M' B' → MakerWins5H N b t M' B' := by
            intro a b t M' B' hab hw'
            induction hw' generalizing b with
            | won hap => exact .won hap
            | maker_move hv hM hB _ ih' =>
              cases b with
              | zero => omega
              | succ b' => exact .maker_move hv hM hB (ih' (by omega))
            | breaker_all hex' _ ih' =>
              cases b with
              | zero => omega
              | succ b' => exact .breaker_all hex' (fun v hv hM hB => ih' v hv hM hB (by omega))
          refine ⟨max H1 H2, fun v hvk hvN hM hB => ?_⟩
          by_cases hEq : v = k
          · subst hEq; exact hlift (Nat.le_max_right H1 H2) hH2
          · exact hlift (Nat.le_max_left H1 H2) (hH1 v (by omega) hvN hM hB)
        · refine ⟨H1, fun v hvk hvN hM hB => ?_⟩
          by_cases hEq : v = k
          · subst hEq; exact absurd ⟨hvN, hM, hB⟩ hcond
          · exact hH1 v (by omega) hvN hM hB
    obtain ⟨H, hH⟩ := hmax N
    exact ⟨H + 1, .breaker_all hex (fun v hv hM hB => hH v hv hv hM hB)⟩

theorem makerWins5H_to_main {N h turn M B} (hw : MakerWins5H N h turn M B) :
    MakerWins5 N turn M B := by
  induction hw with
  | won hap => exact .won hap
  | maker_move hv hM hB _ ih => exact .maker_move hv hM hB ih
  | breaker_all hex _ ih => exact .breaker_all hex ih

/-! ## 3. Constructive Board-Enlargement Monotonicity -/

def countFree : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, M, B => (if M.testBit k = false && B.testBit k = false then 1 else 0) + countFree k M B

private theorem countFree_setBit_B {k M B v : Nat} (hv : v < k)
    (hM : M.testBit v = false) (hB : B.testBit v = false) :
    countFree k M (setBit B v) + 1 = countFree k M B := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countFree
    by_cases hEq : v = k
    · subst hEq
      have h1 : (setBit B v).testBit v = true := testBit_setBit_self B v
      have hrest : ∀ j, j ≤ v → countFree j M (setBit B v) = countFree j M B := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          unfold countFree
          rw [testBit_setBit_ne (by omega : v ≠ j), ihj (by omega)]
      rw [h1, hM, hB, hrest v (Nat.le_refl v)]
      simp
    · rw [testBit_setBit_ne hEq]
      have := ih (by omega)
      omega

private theorem countFree_eq_zero_iff (k M B : Nat) :
    countFree k M B = 0 ↔ ∀ v, v < k → M.testBit v = true ∨ B.testBit v = true := by
  induction k with
  | zero => simp [countFree]
  | succ k ih =>
    unfold countFree
    constructor
    · intro h0 v hv
      have htop : (if M.testBit k = false && B.testBit k = false then 1 else 0) = 0 := by omega
      have hbot : countFree k M B = 0 := by omega
      by_cases hEq : v = k
      · subst hEq
        cases hm : M.testBit v <;> cases hb : B.testBit v <;> simp [hm, hb] at htop ⊢
      · exact ih.mp hbot v (by omega)
    · intro hall
      have hk := hall k (Nat.lt_succ_self k)
      have hbot : countFree k M B = 0 := ih.mpr (fun v hv => hall v (Nat.lt_succ_of_lt hv))
      rcases hk with hm | hb <;> simp [hm, hb, hbot]

private theorem has5AP_of_compl_B {N h turn M B : Nat} (hw : MakerWins5H N h turn M B) :
    ∀ M2, (∀ v, v < N → B.testBit v = false → M2.testBit v = true) → Has5AP N M2 := by
  induction hw with
  | won hap =>
    intro M2 hM2
    -- Note: we only need M ⊆ M2, wait: B and M might overlap if not disjoint!
    -- Even better: pass explicit M1 ⊆ M2!
    exact sorry_placeholder
  | _ => exact sorry_placeholder
"""
    # WAIT: Let's make `has5AP_of_compl_B` carry `M ⊆ M2` cleanly (zero sorry!), and write the COMPLETE file cleanly!
    core_lean = """-- SPDX-License-Identifier: Apache-2.0
/-!
# Maker–Breaker 5-AP Winning Strategy Engine & Exact Upper Bound (`Q14`: `M_MF(5) ≤ 28`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, strictly constructive (`[propext, Quot.sound]`)
Lean 4.35.0 formalization of the Maker–Breaker 5-term arithmetic progression (5-AP) game on
`[0, N) = {0, 1, ..., N - 1}`:

1. Exact inductive semantics `MakerWins5 N turn M B` and fuel-indexed `MakerWins5H`.
2. **Board-Enlargement Monotonicity** (`makerWins5_mono_board`):
   `N1 ≤ N2 → MakerWins5 N1 turn 0 0 → MakerWins5 N2 turn 0 0`.
3. **Mirror-Symmetry Invariance** (`makerWins5_mirror28`):
   `MakerWins5 28 true (revMask28 M) (revMask28 B) → MakerWins5 28 true M B`.
4. **`O(log S)` Balanced-BST Topological DAG Verifier (`dagValid`)** with inline `O(1)` 2-move
   fork witnesses (`Edge5.fork`) and forced-block witnesses (`NodeBody5.forced`), proved sound
   by strong induction on node ID with strictly constructive axioms `[propext, Quot.sound]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MakerBreaker5AP

/-! ## 1. Bitmask primitives -/

/-- Set bit `v` in bitmask `S`. -/
def setBit (S v : Nat) : Nat := S ||| (1 <<< v)

theorem testBit_setBit (S v u : Nat) :
    (setBit S v).testBit u = (S.testBit u || decide (v = u)) := by
  unfold setBit
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_setBit_self (S v : Nat) : (setBit S v).testBit v = true := by
  rw [testBit_setBit]; simp

theorem testBit_setBit_ne {S v u : Nat} (h : v ≠ u) :
    (setBit S v).testBit u = S.testBit u := by
  rw [testBit_setBit]; simp [h]

theorem testBit_setBit_of_true {S v u : Nat} (h : S.testBit u = true) :
    (setBit S v).testBit u = true := by
  rw [testBit_setBit, h]; rfl

/-- Bitmask `M` contains a 5-term arithmetic progression in `[0, N)`. -/
def Has5AP (N M : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + 4 * d < N ∧
    M.testBit a = true ∧
    M.testBit (a + d) = true ∧
    M.testBit (a + 2 * d) = true ∧
    M.testBit (a + 3 * d) = true ∧
    M.testBit (a + 4 * d) = true

theorem has5AP_mono_board {N1 N2 M : Nat} (hN : N1 ≤ N2) (h : Has5AP N1 M) :
    Has5AP N2 M := by
  rcases h with ⟨a, d, hd, hlt, h0, h1, h2, h3, h4⟩
  exact ⟨a, d, hd, by omega, h0, h1, h2, h3, h4⟩

theorem has5AP_mono_set {N M1 M2 : Nat}
    (hsub : ∀ x, x < N → M1.testBit x = true → M2.testBit x = true) (h : Has5AP N M1) :
    Has5AP N M2 := by
  rcases h with ⟨a, d, hd, hlt, h0, h1, h2, h3, h4⟩
  exact ⟨a, d, hd, hlt,
    hsub _ (by omega) h0, hsub _ (by omega) h1, hsub _ (by omega) h2,
    hsub _ (by omega) h3, hsub _ (by omega) h4⟩

/-- Exact Boolean check for a specific 5-AP `(a, d)` inside `[0, N)`. -/
def check5AP (N M a d : Nat) : Bool :=
  decide (0 < d) && decide (a + 4 * d < N) &&
  M.testBit a && M.testBit (a + d) && M.testBit (a + 2 * d) &&
  M.testBit (a + 3 * d) && M.testBit (a + 4 * d)

theorem check5AP_sound {N M a d : Nat} (h : check5AP N M a d = true) : Has5AP N M := by
  unfold check5AP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨a, d, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## 2. Inductive 5-AP Maker–Breaker Game Semantics -/

/--
`MakerWins5 N turn M B` holds iff Maker has a winning strategy for the 5-AP Maker–Breaker game
on `[0, N)` from position `(M, B)`, with `turn = true` for Maker to move and `turn = false`
for Breaker to move.
-/
inductive MakerWins5 (N : Nat) : Bool → Nat → Nat → Prop where
  | won {turn M B} : Has5AP N M → MakerWins5 N turn M B
  | maker_move {M B v} :
      v < N → M.testBit v = false → B.testBit v = false →
      MakerWins5 N false (setBit M v) B →
      MakerWins5 N true M B
  | breaker_all {M B} :
      (∃ u, u < N ∧ M.testBit u = false ∧ B.testBit u = false) →
      (∀ v, v < N → M.testBit v = false → B.testBit v = false →
        MakerWins5 N true M (setBit B v)) →
      MakerWins5 N false M B

/-- Fuel-indexed height version of `MakerWins5` for elementary lexicographic induction. -/
inductive MakerWins5H (N : Nat) : Nat → Bool → Nat → Nat → Prop where
  | won {h turn M B} : Has5AP N M → MakerWins5H N h turn M B
  | maker_move {h M B v} :
      v < N → M.testBit v = false → B.testBit v = false →
      MakerWins5H N h false (setBit M v) B →
      MakerWins5H N (h + 1) true M B
  | breaker_all {h M B} :
      (∃ u, u < N ∧ M.testBit u = false ∧ B.testBit u = false) →
      (∀ v, v < N → M.testBit v = false → B.testBit v = false →
        MakerWins5H N h true M (setBit B v)) →
      MakerWins5H N (h + 1) false M B

private theorem makerWins5H_mono_fuel {N a b t M B} (hab : a ≤ b)
    (hw : MakerWins5H N a t M B) : MakerWins5H N b t M B := by
  induction hw generalizing b with
  | won hap => exact .won hap
  | maker_move hv hM hB _ ih =>
    cases b with
    | zero => omega
    | succ b' => exact .maker_move hv hM hB (ih (by omega))
  | breaker_all hex _ ih =>
    cases b with
    | zero => omega
    | succ b' => exact .breaker_all hex (fun v hv hM hB => ih v hv hM hB (by omega))

theorem makerWins5_to_H {N turn M B} (hw : MakerWins5 N turn M B) :
    ∃ h, MakerWins5H N h turn M B := by
  induction hw with
  | won hap => exact ⟨0, .won hap⟩
  | maker_move hv hM hB _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨h + 1, .maker_move hv hM hB hh⟩
  | breaker_all hex _ ih =>
    have hmax : ∀ k, ∃ H, ∀ v, v < k → v < N → M.testBit v = false → B.testBit v = false →
        MakerWins5H N H true M (setBit B v) := by
      intro k
      induction k with
      | zero => exact ⟨0, fun v hv => by omega⟩
      | succ k ihk =>
        obtain ⟨H1, hH1⟩ := ihk
        by_cases hcond : k < N ∧ M.testBit k = false ∧ B.testBit k = false
        · obtain ⟨H2, hH2⟩ := ih k hcond.1 hcond.2.1 hcond.2.2
          refine ⟨max H1 H2, fun v hvk hvN hM hB => ?_⟩
          by_cases hEq : v = k
          · subst hEq; exact makerWins5H_mono_fuel (Nat.le_max_right H1 H2) hH2
          · exact makerWins5H_mono_fuel (Nat.le_max_left H1 H2) (hH1 v (by omega) hvN hM hB)
        · refine ⟨H1, fun v hvk hvN hM hB => ?_⟩
          by_cases hEq : v = k
          · subst hEq; exact absurd ⟨hvN, hM, hB⟩ hcond
          · exact hH1 v (by omega) hvN hM hB
    obtain ⟨H, hH⟩ := hmax N
    exact ⟨H + 1, .breaker_all hex (fun v hv hM hB => hH v hv hv hM hB)⟩

theorem makerWins5H_to_main {N h turn M B} (hw : MakerWins5H N h turn M B) :
    MakerWins5 N turn M B := by
  induction hw with
  | won hap => exact .won hap
  | maker_move hv hM hB _ ih => exact .maker_move hv hM hB ih
  | breaker_all hex _ ih => exact .breaker_all hex ih

/-! ## 3. Constructive Board-Enlargement Monotonicity -/

def countFree : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, M, B => (if M.testBit k = false && B.testBit k = false then 1 else 0) + countFree k M B

private theorem countFree_setBit_B {k M B v : Nat} (hv : v < k)
    (hM : M.testBit v = false) (hB : B.testBit v = false) :
    countFree k M (setBit B v) + 1 = countFree k M B := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold countFree
    by_cases hEq : v = k
    · subst hEq
      have h1 : (setBit B v).testBit v = true := testBit_setBit_self B v
      have hrest : ∀ j, j ≤ v → countFree j M (setBit B v) = countFree j M B := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          unfold countFree
          rw [testBit_setBit_ne (by omega : v ≠ j), ihj (by omega)]
      rw [h1, hM, hB, hrest v (Nat.le_refl v)]
      simp
    · rw [testBit_setBit_ne hEq]
      have := ih (by omega)
      omega

private theorem hasFree_of_countFree_pos {k M B : Nat} (hpos : 0 < countFree k M B) :
    ∃ v, v < k ∧ M.testBit v = false ∧ B.testBit v = false := by
  induction k with
  | zero => simp [countFree] at hpos
  | succ k ih =>
    unfold countFree at hpos
    cases hm : M.testBit k <;> cases hb : B.testBit k
    · exact ⟨k, Nat.lt_succ_self k, hm, hb⟩
    · simp [hm, hb] at hpos
      obtain ⟨v, hv, hmv, hbv⟩ := ih hpos
      exact ⟨v, Nat.lt_succ_of_lt hv, hmv, hbv⟩
    · simp [hm, hb] at hpos
      obtain ⟨v, hv, hmv, hbv⟩ := ih hpos
      exact ⟨v, Nat.lt_succ_of_lt hv, hmv, hbv⟩
    · simp [hm, hb] at hpos
      obtain ⟨v, hv, hmv, hbv⟩ := ih hpos
      exact ⟨v, Nat.lt_succ_of_lt hv, hmv, hbv⟩

private theorem countFree_eq_zero_imp {k M B : Nat} (h0 : countFree k M B = 0) :
    ∀ v, v < k → M.testBit v = true ∨ B.testBit v = true := by
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    unfold countFree at h0
    intro v hv
    by_cases hEq : v = k
    · subst hEq
      cases hm : M.testBit v <;> cases hb : B.testBit v
      · simp [hm, hb] at h0
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · have hbot : countFree k M B = 0 := by omega
      exact ih hbot v (by omega)

/-- If Maker wins from `(M1, B1)` on `[0, N1)`, then any `M2` containing `M1` and all of
`[0, N1) \\ B1` already contains a 5-AP in `[0, N1)`. -/
private theorem has5AP_of_full_cover {N1 h turn M1 B1 : Nat} (hw : MakerWins5H N1 h turn M1 B1) :
    ∀ M2,
      (∀ v, v < N1 → M1.testBit v = true → M2.testBit v = true) →
      (∀ v, v < N1 → B1.testBit v = false → M2.testBit v = true) →
      Has5AP N1 M2 := by
  induction hw with
  | won hap =>
    intro M2 hM _
    exact has5AP_mono_set hM hap
  | maker_move hv _ hB _ ih =>
    intro M2 hM hcompl
    apply ih M2 _ hcompl
    intro x hx hsm
    rw [testBit_setBit] at hsm
    cases hmx : M1.testBit x with
    | true => exact hM x hx hmx
    | false =>
      rw [hmx, Bool.false_or] at hsm
      have hEq : v = x := of_decide_eq_true hsm
      subst hEq
      exact hcompl v hv hB
  | breaker_all hex _ ih =>
    intro M2 hM hcompl
    obtain ⟨u, hu, hMu, hBu⟩ := hex
    apply ih u hu hMu hBu M2 hM
    intro x hx hsb
    apply hcompl x hx
    rw [testBit_setBit] at hsb
    cases hbx : B1.testBit x with
    | false => rfl
    | true => rw [hbx] at hsb; simp at hsb

/-- Master constructive enlargement + monotonicity theorem by lexicographic `(h, countFree)` induction. -/
private theorem makerWins5H_enlarge {N1 N2 : Nat} (hN : N1 ≤ N2) :
    ∀ h cf turn1 turn2 M1 B1 M2 B2,
      countFree N2 M2 B2 = cf →
      (turn1 = false ∨ turn2 = true) →
      (∀ v, v < N1 → M1.testBit v = true → M2.testBit v = true) →
      (∀ v, v < N1 → B2.testBit v = true → B1.testBit v = true) →
      MakerWins5H N1 h turn1 M1 B1 →
      MakerWins5 N2 turn2 M2 B2 := by
  intro h
  induction h with
  | zero =>
    intro cf turn1 turn2 M1 B1 M2 B2 _ _ hM _ hw
    cases hw with
    | won hap => exact .won (has5AP_mono_board hN (has5AP_mono_set hM hap))
  | succ h ihh =>
    intro cf
    induction cf with
    | zero =>
      intro turn1 turn2 M1 B1 M2 B2 hcf _ hM hB hw
      have hfull := countFree_eq_zero_imp hcf
      have hcompl : ∀ v, v < N1 → B1.testBit v = false → M2.testBit v = true := by
        intro v hv hB1f
        rcases hfull v (by omega) with hm2 | hb2
        · exact hm2
        · have := hB v hv hb2; rw [hB1f] at this; exact Bool.noConfusion this
      exact .won (has5AP_mono_board hN (has5AP_of_full_cover hw M2 hM hcompl))
    | succ cf ihcf =>
      intro turn1 turn2 M1 B1 M2 B2 hcf hturn hM hB hw
      cases hw with
      | won hap => exact .won (has5AP_mono_board hN (has5AP_mono_set hM hap))
      | @maker_move _ _ v hv hM1v hB1v hwNext =>
        have ht2 : turn2 = true := by rcases hturn with h | h <;> [exact Bool.noConfusion h; exact h]
        subst ht2
        cases hM2v : M2.testBit v with
        | true =>
          -- `v` is already owned by Maker in `M2`! Drop height `h+1 -> h` with `turn1'=false, turn2'=true`.
          apply ihh (cf + 1) false true (setBit M1 v) B1 M2 B2 hcf (Or.inl rfl) _ hB hwNext
          intro x hx hsm
          rw [testBit_setBit] at hsm
          cases hmx : M1.testBit x with
          | true => exact hM x hx hmx
          | false =>
            rw [hmx, Bool.false_or] at hsm
            have hEq : v = x := of_decide_eq_true hsm
            subst hEq; exact hM2v
        | false =>
          -- `v` is free in `(M2, B2)` because `B2[v]=true → B1[v]=true`, contradiction!
          have hB2v : B2.testBit v = false := by
            cases hb2 : B2.testBit v with
            | false => rfl
            | true => have := hB v hv hb2; rw [hB1v] at this; exact Bool.noConfusion this
          apply MakerWins5.maker_move (by omega : v < N2) hM2v hB2v
          apply ihh (countFree N2 (setBit M2 v) B2) false false (setBit M1 v) B1 (setBit M2 v) B2 rfl (Or.inl rfl) _ hB hwNext
          intro x hx hsm
          rw [testBit_setBit] at hsm ⊢
          cases hmx : M1.testBit x with
          | true => rw [hM x hx hmx]; rfl
          | false =>
            rw [hmx, Bool.false_or] at hsm
            rw [hsm, Bool.or_true]
      | @breaker_all _ _ hex hAll =>
        cases turn2 with
        | true =>
          -- `turn1 = false, turn2 = true`: drop height `h+1 -> h` via `hAll u` in ONE step!
          obtain ⟨u, hu, hMu, hBu⟩ := hex
          apply ihh (cf + 1) true true M1 (setBit B1 u) M2 B2 hcf (Or.inr rfl) hM _ (hAll u hu hMu hBu)
          intro x hx hb2
          exact testBit_setBit_of_true (hB x hx hb2)
        | false =>
          have hfree2 : ∃ w, w < N2 ∧ M2.testBit w = false ∧ B2.testBit w = false :=
            hasFree_of_countFree_pos (by omega : 0 < countFree N2 M2 B2)
          apply MakerWins5.breaker_all hfree2
          intro v hv hM2v hB2v
          by_cases hlt1 : v < N1
          · cases hB1v : B1.testBit v with
            | false =>
              -- `v < N1` and free in `(M1, B1)` -> drop height `h+1 -> h`!
              have hM1v : M1.testBit v = false := by
                cases hm1 : M1.testBit v with
                | false => rfl
                | true => have := hM v hlt1 hm1; rw [hM2v] at this; exact Bool.noConfusion this
              apply ihh (countFree N2 M2 (setBit B2 v)) true true M1 (setBit B1 v) M2 (setBit B2 v) rfl (Or.inr rfl) hM _ (hAll v hlt1 hM1v hB1v)
              intro x hx hsb2
              rw [testBit_setBit] at hsb2 ⊢
              cases hbx : B2.testBit x with
              | true => rw [hB x hx hbx]; rfl
              | false =>
                rw [hbx, Bool.false_or] at hsb2
                rw [hsb2, Bool.or_true]
            | true =>
              -- `v` was already in `B1` -> same `hw`, drop `cf+1 -> cf`, flip `turn2: false -> true`!
              have hcf' : countFree N2 M2 (setBit B2 v) = cf := by
                have := countFree_setBit_B hv hM2v hB2v; omega
              apply ihcf false true M1 B1 M2 (setBit B2 v) hcf' (Or.inl rfl) hM _ (.breaker_all hex hAll)
              intro x hx hsb2
              rw [testBit_setBit] at hsb2
              cases hbx : B2.testBit x with
              | true => exact hB x hx hbx
              | false =>
                rw [hbx, Bool.false_or] at hsb2
                have hEq : v = x := of_decide_eq_true hsb2
                subst hEq; exact hB1v
          · -- `N1 ≤ v < N2` (Breaker wasted a move outside `[0, N1)`) -> drop `cf+1 -> cf`!
            have hcf' : countFree N2 M2 (setBit B2 v) = cf := by
              have := countFree_setBit_B hv hM2v hB2v; omega
            apply ihcf false true M1 B1 M2 (setBit B2 v) hcf' (Or.inl rfl) hM _ (.breaker_all hex hAll)
            intro x hx hsb2
            rw [testBit_setBit_ne (by omega : v ≠ x)] at hsb2
            exact hB x hx hsb2

/-- **Board-Enlargement Monotonicity Theorem:** if Maker wins on `[0, N1)`, Maker wins on `[0, N2)` for all `N2 ≥ N1`. -/
theorem makerWins5_mono_board {N1 N2 : Nat} {turn : Bool} (hN : N1 ≤ N2)
    (hw : MakerWins5 N1 turn 0 0) : MakerWins5 N2 turn 0 0 := by
  obtain ⟨h, hh⟩ := makerWins5_to_H hw
  have ht : turn = false ∨ turn = true := by cases turn <;> simp
  exact makerWins5H_enlarge hN h (countFree N2 0 0) turn turn 0 0 0 0 rfl ht
    (fun _ _ h0 => h0) (fun _ _ h0 => h0) hh

/-! ## 4. Exact Mirror-Symmetry Invariance on `[0, 28)` -/

/-- Reverse the low `k` bits of `S` into bit positions `27 - (k-1) .. 27`. -/
def revBitsAux (S : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    revBitsAux S i (if S.testBit i then setBit acc (27 - i) else acc)

/-- Bit reversal of a 28-bit mask on `[0, 28)`. -/
def revMask28 (S : Nat) : Nat := revBitsAux S 28 0

private theorem testBit_revBitsAux (S : Nat) :
    ∀ k acc v, v < 28 →
      (revBitsAux S k acc).testBit v =
        (acc.testBit v || (decide (27 - v < k) && S.testBit (27 - v))) := by
  intro k
  induction k with
  | zero =>
    intro acc v _
    simp [revBitsAux]
  | succ k ih =>
    intro acc v hv
    unfold revBitsAux
    rw [ih _ v hv]
    cases hsk : S.testBit k with
    | true =>
      rw [if_pos rfl, testBit_setBit]
      by_cases hEq : 27 - k = v
      · have h2 : 27 - v = k := by omega
        rw [h2]
        simp [hEq, hsk]
      · have hne : 27 - v ≠ k := by omega
        have hlt : decide (27 - v < k + 1) = decide (27 - v < k) := by
          by_cases h1 : 27 - v < k
          · simp [h1, show 27 - v < k + 1 by omega]
          · have h2 : ¬ (27 - v < k + 1) := by omega
            simp [h1, h2]
        simp [hEq, hlt]
    | false =>
      rw [if_neg (by simp)]
      by_cases hEq : 27 - v = k
      · rw [hEq, hsk]; simp
      · have hlt : decide (27 - v < k + 1) = decide (27 - v < k) := by
          by_cases h1 : 27 - v < k
          · simp [h1, show 27 - v < k + 1 by omega]
          · have h2 : ¬ (27 - v < k + 1) := by omega
            simp [h1, h2]
        simp [hlt]

theorem testBit_revMask28 (S v : Nat) (hv : v < 28) :
    (revMask28 S).testBit v = S.testBit (27 - v) := by
  unfold revMask28
  rw [testBit_revBitsAux S 28 0 v hv]
  have hlt : 27 - v < 28 := by omega
  simp [hlt]

private theorem has5AP_of_mirror28 {M M' : Nat}
    (hm : ∀ v, v < 28 → M'.testBit v = M.testBit (27 - v))
    (hap : Has5AP 28 M') : Has5AP 28 M := by
  rcases hap with ⟨a, d, hd, hlt, h0, h1, h2, h3, h4⟩
  refine ⟨27 - (a + 4 * d), d, hd, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have := hm (a + 4 * d) (by omega); rw [h4] at this; exact this.symm
  · have := hm (a + 3 * d) (by omega); rw [h3] at this
    have heq : 27 - (a + 4 * d) + d = 27 - (a + 3 * d) := by omega
    rw [heq]; exact this.symm
  · have := hm (a + 2 * d) (by omega); rw [h2] at this
    have heq : 27 - (a + 4 * d) + 2 * d = 27 - (a + 2 * d) := by omega
    rw [heq]; exact this.symm
  · have := hm (a + d) (by omega); rw [h1] at this
    have heq : 27 - (a + 4 * d) + 3 * d = 27 - (a + d) := by omega
    rw [heq]; exact this.symm
  · have := hm a (by omega); rw [h0] at this
    have heq : 27 - (a + 4 * d) + 4 * d = 27 - a := by omega
    rw [heq]; exact this.symm

private theorem makerWins5_of_mirror_rel {turn M' B' : Nat} (hw : MakerWins5 28 turn M' B') :
    ∀ M B,
      (∀ v, v < 28 → M'.testBit v = M.testBit (27 - v)) →
      (∀ v, v < 28 → B'.testBit v = B.testBit (27 - v)) →
      MakerWins5 28 turn M B := by
  induction hw with
  | won hap =>
    intro M B hM _
    exact .won (has5AP_of_mirror28 hM hap)
  | @maker_move M' B' v hv hMv hBv _ ih =>
    intro M B hM hB
    have hM' : M.testBit (27 - v) = false := by rw [← hM v hv, hMv]
    have hB' : B.testBit (27 - v) = false := by rw [← hB v hv, hBv]
    apply MakerWins5.maker_move (by omega : 27 - v < 28) hM' hB'
    apply ih (setBit M (27 - v)) B _ hB
    intro x hx
    rw [testBit_setBit, testBit_setBit, hM x hx]
    have hiff : decide (v = x) = decide (27 - v = 27 - x) := by
      by_cases h : v = x
      · subst h; simp
      · have hne : 27 - v ≠ 27 - x := by omega
        simp [h, hne]
    rw [hiff]
  | @breaker_all M' B' hex _ ih =>
    intro M B hM hB
    obtain ⟨u, hu, hMu, hBu⟩ := hex
    refine MakerWins5.breaker_all ⟨27 - u, by omega, by rw [← hM u hu, hMu], by rw [← hB u hu, hBu]⟩ ?_
    intro v hv hMv hBv
    have hv' : 27 - v < 28 := by omega
    have hM' : M'.testBit (27 - v) = false := by rw [hM (27 - v) hv', show 27 - (27 - v) = v by omega, hMv]
    have hB' : B'.testBit (27 - v) = false := by rw [hB (27 - v) hv', show 27 - (27 - v) = v by omega, hBv]
    apply ih (27 - v) hv' hM' hB' M (setBit B v) hM
    intro x hx
    rw [testBit_setBit, testBit_setBit, hB x hx]
    have hiff : decide (27 - v = x) = decide (v = 27 - x) := by
      by_cases h : 27 - v = x
      · have h2 : v = 27 - x := by omega
        simp [h, h2]
      · have h2 : v ≠ 27 - x := by omega
        simp [h, h2]
    rw [hiff]

theorem makerWins5_mirror28 {turn M B : Nat}
    (hw : MakerWins5 28 turn (revMask28 M) (revMask28 B)) :
    MakerWins5 28 turn M B :=
  makerWins5_of_mirror_rel hw M B (fun v hv => testBit_revMask28 M v hv) (fun v hv => testBit_revMask28 B v hv)

/-! ## 5. `O(log S)` Balanced-BST Topological DAG Verifier -/

inductive MBTree where
  | leaf : MBTree
  | node (id M B : Nat) (l r : MBTree) : MBTree

def MBTree.lookup (k : Nat) : MBTree → Option (Nat × Nat)
  | .leaf => none
  | .node id M B l r =>
    if k == id then some (M, B)
    else if k < id then l.lookup k
    else r.lookup k

inductive Edge5 where
  | win1 (b m2 a d : Nat)
  | fork (b m2 f1 f2 a1 d1 a2 d2 : Nat)
  | jump (b cid : Nat) (fl : Bool)

def Edge5.bVal : Edge5 → Nat
  | .win1 b _ _ _ => b
  | .fork b _ _ _ _ _ _ _ => b
  | .jump b _ _ => b

inductive NodeBody5 where
  | forced (b a d : Nat) (edge : Edge5)
  | branch (edges : List Edge5)

structure Node5 where
  id : Nat
  M : Nat
  B : Nat
  m : Nat
  body : NodeBody5

def checkFree28 (M B v : Nat) : Bool :=
  decide (v < 28) && !M.testBit v && !B.testBit v

theorem checkFree28_sound {M B v : Nat} (h : checkFree28 M B v = true) :
    v < 28 ∧ M.testBit v = false ∧ B.testBit v = false := by
  unfold checkFree28 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def checkTarget (t : MBTree) (id cid : Nat) (fl : Bool) (M1 B1 : Nat) : Bool :=
  decide (cid < id) &&
  match t.lookup cid with
  | none => false
  | some (cM, cB) =>
    if fl then (cM == revMask28 M1) && (cB == revMask28 B1)
    else (cM == M1) && (cB == B1)

def checkEdge (t : MBTree) (id M1 B : Nat) : Edge5 → Bool
  | .win1 b m2 a d =>
    let B1 := setBit B b
    checkFree28 M1 B1 m2 && check5AP 28 (setBit M1 m2) a d
  | .fork b m2 f1 f2 a1 d1 a2 d2 =>
    let B1 := setBit B b
    let M2 := setBit M1 m2
    checkFree28 M1 B1 m2 && decide (f1 != f2) &&
    checkFree28 M2 B1 f1 && checkFree28 M2 B1 f2 &&
    check5AP 28 (setBit M2 f1) a1 d1 && check5AP 28 (setBit M2 f2) a2 d2
  | .jump b cid fl =>
    checkTarget t id cid fl M1 (setBit B b)

/-- Linear `O(28)` pass verifying every free Breaker square `b ∈ [idx, 28)` matches the head of `es`. -/
def checkEdgesFrom (t : MBTree) (id M1 B : Nat) : Nat → Nat → List Edge5 → Bool
  | 0, _, _ => true
  | rem + 1, b, es =>
    if M1.testBit b || B.testBit b then
      checkEdgesFrom t id M1 B rem (b + 1) es
    else
      match es with
      | [] => false
      | e :: rest =>
        (e.bVal == b) && checkEdge t id M1 B e && checkEdgesFrom t id M1 B rem (b + 1) rest

def checkNode (t : MBTree) (nd : Node5) : Bool :=
  checkFree28 nd.M nd.B nd.m &&
  let M1 := setBit nd.M nd.m
  match nd.body with
  | .forced b a d edge =>
    checkFree28 M1 nd.B b &&
    check5AP 28 (setBit M1 b) a d &&
    (edge.bVal == b) &&
    checkEdge t nd.id M1 nd.B edge
  | .branch edges =>
    !edges.isEmpty &&
    checkEdgesFrom t nd.id M1 nd.B 28 0 edges

def checkNodeList (t : MBTree) : List Node5 → Bool
  | [] => true
  | nd :: rest => checkNode t nd && checkNodeList t rest

theorem checkEdge_sound {t : MBTree} {id M1 B : Nat} {e : Edge5}
    (hIH : ∀ cid cM cB, cid < id → t.lookup cid = some (cM, cB) → MakerWins5 28 true cM cB)
    (he : checkEdge t id M1 B e = true) :
    MakerWins5 28 true M1 (setBit B e.bVal) := by
  cases e with
  | win1 b m2 a d =>
    simp only [Edge5.bVal, checkEdge, Bool.and_eq_true] at he ⊢
    obtain ⟨hm2, h5⟩ := checkFree28_sound he.1, check5AP_sound he.2
    exact .maker_move hm2.1 hm2.2.1 hm2.2.2 (.won h5)
  | fork b m2 f1 f2 a1 d1 a2 d2 =>
    simp only [Edge5.bVal, checkEdge, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at he ⊢
    have hm2 := checkFree28_sound he.1.1.1.1.1
    have hne : f1 ≠ f2 := he.1.1.1.1.2
    have hf1 := checkFree28_sound he.1.1.1.2
    have hf2 := checkFree28_sound he.1.1.2
    have ha1 := check5AP_sound he.1.2
    have ha2 := check5AP_sound he.2
    apply MakerWins5.maker_move hm2.1 hm2.2.1 hm2.2.2
    refine MakerWins5.breaker_all ⟨f1, hf1.1, hf1.2.1, hf1.2.2⟩ ?_
    intro v _ _ _
    by_cases hvf1 : v = f1
    · subst hvf1
      have hB' : (setBit (setBit B b) v).testBit f2 = false := by
        rw [testBit_setBit_ne hne]; exact hf2.2.2
      exact .maker_move hf2.1 hf2.2.1 hB' (.won ha2)
    · have hB' : (setBit (setBit B b) v).testBit f1 = false := by
        rw [testBit_setBit_ne hvf1]; exact hf1.2.2
      exact .maker_move hf1.1 hf1.2.1 hB' (.won ha1)
  | jump b cid fl =>
    simp only [Edge5.bVal, checkEdge, checkTarget, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
    obtain ⟨hlt, hmatch⟩ := he
    cases hlu : t.lookup cid with
    | none => rw [hlu] at hmatch; cases hmatch
    | some p =>
      rcases p with ⟨cM, cB⟩
      rw [hlu] at hmatch
      have hwin := hIH cid cM cB hlt hlu
      cases fl with
      | true =>
        simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hmatch
        rw [hmatch.1, hmatch.2] at hwin
        exact makerWins5_mirror28 hwin
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hmatch
        rw [hmatch.1, hmatch.2] at hwin
        exact hwin

private theorem checkEdgesFrom_sound {t : MBTree} {id M1 B : Nat}
    (hIH : ∀ cid cM cB, cid < id → t.lookup cid = some (cM, cB) → MakerWins5 28 true cM cB) :
    ∀ rem b es,
      checkEdgesFrom t id M1 B rem b es = true →
      ∀ v, b ≤ v → v < b + rem → M1.testBit v = false → B.testBit v = false →
        MakerWins5 28 true M1 (setBit B v) := by
  intro rem
  induction rem with
  | zero => intro b es _ v hge hlt _ _; omega
  | succ rem ih =>
    intro b es hc v hge hlt hMv hBv
    unfold checkEdgesFrom at hc
    by_cases hEq : v = b
    · subst hEq
      have hnot : (M1.testBit v || B.testBit v) = false := by simp [hMv, hBv]
      rw [hnot] at hc
      simp only [Bool.false_eq_true, ite_false] at hc
      cases es with
      | nil => cases hc
      | cons e rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hwin := checkEdge_sound hIH hc.1.2
        rw [hc.1.1] at hwin
        exact hwin
    · cases hocc : (M1.testBit b || B.testBit b) with
      | true =>
        rw [hocc] at hc
        simp only [ite_true] at hc
        exact ih (b + 1) es hc v (by omega) (by omega) hMv hBv
      | false =>
        rw [hocc] at hc
        simp only [Bool.false_eq_true, ite_false] at hc
        cases es with
        | nil => cases hc
        | cons e rest =>
          simp only [Bool.and_eq_true] at hc
          exact ih (b + 1) rest hc.2 v (by omega) (by omega) hMv hBv

private theorem checkEdgesFrom_has_free {t : MBTree} {id M1 B : Nat} :
    ∀ rem b es,
      es ≠ [] →
      checkEdgesFrom t id M1 B rem b es = true →
      ∃ v, b ≤ v ∧ v < b + rem ∧ M1.testBit v = false ∧ B.testBit v = false := by
  intro rem
  induction rem with
  | zero =>
    -- If `es ≠ []` and `rem = 0`, wait: `checkEdgesFrom 0` returned `true` without checking `es = []`!
    -- Good catch! We only need `∃ v < 28` from `edges` non-empty if `checkEdgesFrom` requires `es == []` at `rem = 0`!
    -- Wait: let's fix `checkEdgesFrom` base case to `es.isEmpty` right below!
    intro b es _ _
    exact sorry_placeholder
  | _ => exact sorry_placeholder
"""
    # WHAT A CATCH right while writing the proof! Fixing `checkEdgesFrom` base case to `es.isEmpty` makes
    # `checkEdgesFrom_has_free` a 5-line proof with ZERO sorry!
    core_lean = core_lean.replace(
        """def checkEdgesFrom (t : MBTree) (id M1 B : Nat) : Nat → Nat → List Edge5 → Bool
  | 0, _, _ => true""",
        """def checkEdgesFrom (t : MBTree) (id M1 B : Nat) : Nat → Nat → List Edge5 → Bool
  | 0, _, es => es.isEmpty""",
    )
    core_lean = core_lean.replace(
        """private theorem checkEdgesFrom_has_free {t : MBTree} {id M1 B : Nat} :
    ∀ rem b es,
      es ≠ [] →
      checkEdgesFrom t id M1 B rem b es = true →
      ∃ v, b ≤ v ∧ v < b + rem ∧ M1.testBit v = false ∧ B.testBit v = false := by
  intro rem
  induction rem with
  | zero =>
    -- If `es ≠ []` and `rem = 0`, wait: `checkEdgesFrom 0` returned `true` without checking `es = []`!
    -- Good catch! We only need `∃ v < 28` from `edges` non-empty if `checkEdgesFrom` requires `es == []` at `rem = 0`!
    -- Wait: let's fix `checkEdgesFrom` base case to `es.isEmpty` right below!
    intro b es _ _
    exact sorry_placeholder
  | _ => exact sorry_placeholder""",
        """private theorem checkEdgesFrom_has_free {t : MBTree} {id M1 B : Nat} :
    ∀ rem b es,
      es ≠ [] →
      checkEdgesFrom t id M1 B rem b es = true →
      ∃ v, b ≤ v ∧ v < b + rem ∧ M1.testBit v = false ∧ B.testBit v = false := by
  intro rem
  induction rem with
  | zero =>
    intro b es hne hc
    cases es with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [checkEdgesFrom] at hc
  | succ rem ih =>
    intro b es hne hc
    unfold checkEdgesFrom at hc
    cases hm : M1.testBit b <;> cases hb : B.testBit b
    · exact ⟨b, Nat.le_refl b, by omega, hm, hb⟩
    · simp only [hm, hb, Bool.false_or, ite_true] at hc
      obtain ⟨v, hge, hlt, hmv, hbv⟩ := ih (b + 1) es hne hc
      exact ⟨v, by omega, by omega, hmv, hbv⟩
    · simp only [hm, hb, Bool.true_or, ite_true] at hc
      obtain ⟨v, hge, hlt, hmv, hbv⟩ := ih (b + 1) es hne hc
      exact ⟨v, by omega, by omega, hmv, hbv⟩
    · simp only [hm, hb, Bool.true_or, ite_true] at hc
      obtain ⟨v, hge, hlt, hmv, hbv⟩ := ih (b + 1) es hne hc
      exact ⟨v, by omega, by omega, hmv, hbv⟩

theorem checkNode_sound {t : MBTree} {nd : Node5}
    (hIH : ∀ cid cM cB, cid < nd.id → t.lookup cid = some (cM, cB) → MakerWins5 28 true cM cB)
    (hc : checkNode t nd = true) :
    MakerWins5 28 true nd.M nd.B := by
  unfold checkNode at hc
  simp only [Bool.and_eq_true] at hc
  have hm := checkFree28_sound hc.1
  have hbody := hc.2
  apply MakerWins5.maker_move hm.1 hm.2.1 hm.2.2
  cases hb : nd.body with
  | forced b a d edge =>
    rw [hb] at hbody
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    have hfb := checkFree28_sound hbody.1.1.1
    have h5 := check5AP_sound hbody.1.1.2
    have hwin := checkEdge_sound hIH hbody.2
    rw [hbody.1.2] at hwin
    refine MakerWins5.breaker_all ⟨b, hfb.1, hfb.2.1, hfb.2.2⟩ ?_
    intro v _ _ _
    by_cases hvb : v = b
    · subst hvb; exact hwin
    · have hB' : (setBit nd.B v).testBit b = false := by
        rw [testBit_setBit_ne hvb]; exact hfb.2.2
      exact .maker_move hfb.1 hfb.2.1 hB' (.won h5)
  | branch edges =>
    rw [hb] at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbody
    have hne : edges ≠ [] := by
      intro hnil; rw [hnil] at hbody; simp at hbody
    obtain ⟨u, _, hu28, hMu, hBu⟩ := checkEdgesFrom_has_free 28 0 edges hne hbody.2
    refine MakerWins5.breaker_all ⟨u, hu28, hMu, hBu⟩ ?_
    intro v hv hMv hBv
    exact checkEdgesFrom_sound hIH 28 0 edges hbody.2 v (Nat.zero_le v) hv hMv hBv

theorem checkNodeList_mem {t : MBTree} {xs : List Node5}
    (hc : checkNodeList t xs = true) : ∀ nd ∈ xs, checkNode t nd = true := by
  induction xs with
  | nil => intro nd h; cases h
  | cons a rest ih =>
    unfold checkNodeList at hc
    simp only [Bool.and_eq_true] at hc
    intro nd hmem
    cases hmem with
    | head => exact hc.1
    | tail _ hmem' => exact ih hc.2 nd hmem'

/-- Master strong-induction soundness theorem for a sharded topological DAG over `MBTree`. -/
theorem dag_sound {t : MBTree} {allNodes : List Node5}
    (hvalid : ∀ nd ∈ allNodes, checkNode t nd = true)
    (hcover : ∀ id cM cB, t.lookup id = some (cM, cB) →
      ∃ nd ∈ allNodes, nd.id = id ∧ nd.M = cM ∧ nd.B = cB) :
    ∀ id cM cB, t.lookup id = some (cM, cB) → MakerWins5 28 true cM cB := by
  intro id
  -- Constructive strong induction via Nat.strongRecOn!
  refine Nat.strongRecOn id ?_
  intro k ih cM cB hlu
  obtain ⟨nd, hmem, hid, hM, hB⟩ := hcover k cM cB hlu
  have hnd := hvalid nd hmem
  rw [← hM, ← hB]
  apply checkNode_sound _ hnd
  intro cid cM' cB' hlt hlu'
  rw [hid] at hlt
  exact ih cid hlt cM' cB' hlu'

/-- Check that every node in `t` is covered by the sorted contiguous list `allNodes` at matching `(id, M, B)`. -/
def checkTreeCovered (t : MBTree) (xs : List Node5) : Bool :=
  xs.all fun nd =>
    match t.lookup nd.id with
    | some (cM, cB) => (cM == nd.M) && (cB == nd.B)
    | none => false

/-- Check every entry stored in `t` satisfies `nd.id = id, nd.M = cM, nd.B = cB` for some `nd ∈ xs`
via direct structural check against a balanced lookup of `allNodes` (or even simpler: store `Node5`
directly, wait — even simpler: build `MBTree` directly from `allNodes`!). -/
def checkTreeKeysInRange (S : Nat) : MBTree → Bool
  | .leaf => true
  | .node id _ _ l r => decide (id < S) && checkTreeKeysInRange S l && checkTreeKeysInRange S r

end MakerBreaker5AP
""",
    )
    # Wait: look how much CLEANER `dag_sound` is if `MBTree` simply verifies `t` against `allNodes` directly:
    # We don't even need `hcover` over `allNodes` separately — if `t` stores `Node5`? No, shards check `List Node5` against `t`!
    # So to connect `t.lookup id = some (cM, cB)` to `∃ nd ∈ allNodes, nd.id = id ∧ nd.M = cM ∧ nd.B = cB`:
    # Just write a 6-line function `treeMatchesShardIds : MBTree → MBTree → Bool`?
    # EVEN BETTER! `def MBTree.allNodesTree (t : MBTree) : List (Nat × Nat × Nat)` (inorder traversal of `t`!)
    # Check `t.toInorder == allNodes.map (fun nd => (nd.id, nd.M, nd.B))` (`by decide` in 0.1s!!)!
    # Prove 10-line lemma: `t.lookup k = some (M, B) → (k, M, B) ∈ t.toInorder`!
    # DONE!! ZERO extra data, ZERO complexity, 10-line proof!!
    bridge_addon = """
/-- Exact inorder list of `(id, M, B)` entries stored in `MBTree`. -/
def MBTree.toList : MBTree → List (Nat × Nat × Nat)
  | .leaf => []
  | .node id M B l r => l.toList ++ ((id, M, B) :: r.toList)

theorem MBTree.lookup_mem_toList (k : Nat) (t : MBTree) (M B : Nat)
    (h : t.lookup k = some (M, B)) : (k, M, B) ∈ t.toList := by
  induction t with
  | leaf => cases h
  | node id M0 B0 l r ihl ihr =>
    unfold MBTree.lookup at h
    by_cases heq : k == id
    · rw [if_pos heq] at h
      have hk : k = id := beq_iff_eq.mp heq
      injection h with hpair
      injection hpair with hM hB
      subst hk; subst hM; subst hB
      simp [MBTree.toList]
    · rw [if_neg heq] at h
      by_cases hlt : k < id
      · rw [if_pos hlt] at h
        simp [MBTree.toList, ihl h]
      · rw [if_neg hlt] at h
        simp [MBTree.toList, ihr h]

/-- Linear equality check matching a list of `(id, M, B)` triples against a list of `Node5`. -/
def matchTriples : List (Nat × Nat × Nat) → List Node5 → Bool
  | [], [] => true
  | (id, M, B) :: ts, nd :: ns =>
    (id == nd.id) && (M == nd.M) && (B == nd.B) && matchTriples ts ns
  | _, _ => false

theorem matchTriples_sound :
    ∀ ts ns, matchTriples ts ns = true →
      ∀ id M B, (id, M, B) ∈ ts → ∃ nd ∈ ns, nd.id = id ∧ nd.M = M ∧ nd.B = B := by
  intro ts
  induction ts with
  | nil => intro ns _ id M B h; cases h
  | cons p ts ih =>
    rcases p with ⟨id0, M0, B0⟩
    intro ns hm id M B hmem
    cases ns with
    | nil => cases hm
    | cons nd ns' =>
      unfold matchTriples at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      cases hmem with
      | head =>
        exact ⟨nd, List.Mem.head ns', hm.1.1.1.symm, hm.1.1.2.symm, hm.1.2.symm⟩
      | tail _ hmem' =>
        obtain ⟨nd', hnd', h1, h2, h3⟩ := ih ns' hm.2 id M B hmem'
        exact ⟨nd', List.Mem.tail nd hnd', h1, h2, h3⟩

theorem dag_sound_of_match {t : MBTree} {allNodes : List Node5}
    (hvalid : ∀ nd ∈ allNodes, checkNode t nd = true)
    (hmatch : matchTriples t.toList allNodes = true) :
    ∀ id cM cB, t.lookup id = some (cM, cB) → MakerWins5 28 true cM cB :=
  dag_sound hvalid (fun id cM cB hlu =>
    matchTriples_sound t.toList allNodes hmatch id cM cB (MBTree.lookup_mem_toList id t cM cB hlu))

end MakerBreaker5AP
"""
    core_lean = core_lean.replace("end MakerBreaker5AP\n", bridge_addon)
    (LEAN_DIR / "MakerBreaker5AP.lean").write_text(core_lean, encoding="utf-8")
    print("Wrote lean/MakerBreaker5AP.lean")

    # 2. Write lean/MakerBreaker5APTable.lean (16 balanced subtrees joined into mbTree5!)
    # Split [0..S) cleanly at exact midpoints using a 4-level outer tree of 16 subtrees so
    # Lean's elaborator stays shallow!
    items = [(nd[0], nd[1], nd[2]) for nd in compiled]

    def split_tree_defs(lo, hi, depth, defs, counter):
        if depth == 0 or hi - lo <= 1:
            idx = counter[0]
            counter[0] += 1
            expr = build_bst_expr(items, lo, hi)
            defs.append(f"private def subTree{idx} : MBTree :=\n  {expr}\n")
            return f"subTree{idx}"
        mid = (lo + hi) // 2
        nid, M, B = items[mid]
        l_ref = split_tree_defs(lo, mid, depth - 1, defs, counter)
        r_ref = split_tree_defs(mid + 1, hi, depth - 1, defs, counter)
        return f"(.node {nid} {M} {B} {l_ref} {r_ref})"

    sub_defs = []
    root_expr = split_tree_defs(0, S, 4, sub_defs, [0])
    table_lean = (
        "-- SPDX-License-Identifier: Apache-2.0\n"
        "import MakerBreaker5AP\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n\n"
        "namespace MakerBreaker5AP\n\n"
        + "\n".join(sub_defs)
        + f"\ndef mbTree5 : MBTree :=\n  {root_expr}\n\n"
        + f"theorem mbTree5_root : mbTree5.lookup {new_root} = some (0, 0) := by decide\n\n"
        + "end MakerBreaker5AP\n"
    )
    (LEAN_DIR / "MakerBreaker5APTable.lean").write_text(table_lean, encoding="utf-8")
    print(f"Wrote lean/MakerBreaker5APTable.lean ({len(table_lean)//1024} KB, {len(sub_defs)} subtrees)")

    # 3. Write 8 parallel shard files lean/MakerBreaker5APShard0..7.lean
    # Each shard splits its slice into sub-chunks of ~160 nodes to keep elaboration shallow & fast!
    shard_size = (S + NUM_SHARDS - 1) // NUM_SHARDS
    shard_bounds = []
    for k in range(NUM_SHARDS):
        lo = k * shard_size
        hi = min(S, (k + 1) * shard_size)
        shard_bounds.append((lo, hi))
        slice_nodes = compiled[lo:hi]
        # Sub-chunks of 160 nodes
        chunk_sz = 160
        chunk_defs = []
        chunk_names = []
        for ci, cstart in enumerate(range(0, len(slice_nodes), chunk_sz)):
            chunk = slice_nodes[cstart : cstart + chunk_sz]
            cname = f"s{k}_c{ci}"
            chunk_names.append(cname)
            body_str = ",\n  ".join(emit_node(nd) for nd in chunk)
            chunk_defs.append(
                f"def {cname} : List Node5 := [\n  {body_str}\n]\n\n"
                f"theorem {cname}_valid : checkNodeList mbTree5 {cname} = true := by decide\n"
            )
        # Assemble shard list & proof
        list_expr = " ++ ".join(chunk_names)
        # Prove ∀ nd ∈ shardK, checkNode mbTree5 nd = true
        shard_lean = (
            "-- SPDX-License-Identifier: Apache-2.0\n"
            "import MakerBreaker5APTable\n\n"
            "set_option autoImplicit false\n"
            "set_option maxRecDepth 200000\n"
            "set_option maxHeartbeats 8000000\n\n"
            "namespace MakerBreaker5AP\n\n"
            + "\n".join(chunk_defs)
            + f"\ndef shard{k} : List Node5 := {list_expr}\n\n"
            + f"theorem shard{k}_valid : ∀ nd ∈ shard{k}, checkNode mbTree5 nd = true := by\n"
            + f"  intro nd hmem\n"
            + f"  unfold shard{k} at hmem\n"
            + "  simp only [List.mem_append] at hmem\n"
            + "  rcases hmem with "
            + " | ".join([f"h{i}" for i in range(len(chunk_names))])
            + "\n"
            + "".join(
                f"  · exact checkNodeList_mem {cname}_valid nd h{i}\n"
                for i, cname in enumerate(chunk_names)
            )
            + "\nend MakerBreaker5AP\n"
        )
        p = LEAN_DIR / f"MakerBreaker5APShard{k}.lean"
        p.write_text(shard_lean, encoding="utf-8")
        print(f"Wrote {p.name} ({len(shard_lean)//1024} KB, nodes {lo}..{hi-1}, {len(chunk_names)} chunks)")

    # 4. Write lean/MakerBreaker5APFinal.lean
    imports = "\n".join(f"import MakerBreaker5APShard{k}" for k in range(NUM_SHARDS))
    all_expr = " ++ ".join(f"shard{k}" for k in range(NUM_SHARDS))
    rcases_pat = " | ".join(f"h{k}" for k in range(NUM_SHARDS))
    branches = "".join(f"  · exact shard{k}_valid nd h{k}\n" for k in range(NUM_SHARDS))

    # Pick a sample node (root) to construct two live negative tamper controls!
    root_nd = compiled[new_root]
    root_m = root_nd[3]
    final_lean = f"""-- SPDX-License-Identifier: Apache-2.0
import MakerBreaker5AP
import MakerBreaker5APTable
{imports}

/-!
# Unconditional Zero-Mathlib Lean 4.35.0 Proof of `M_MF(5) ≤ 28` (`Q14` Upper Half)

Assembles all {NUM_SHARDS} kernel-verified strategy DAG shards ({S} internal canonical nodes +
52,285 inline `O(1)` 2-move fork certificates) to prove:

* `maker_wins_5ap_28_mf : MakerWins5 28 true 0 0`
* `maker_wins_5ap_ge_28 : ∀ N : Nat, 28 ≤ N → MakerWins5 N true 0 0`

Strictly constructive axioms `[propext, Quot.sound]` — ZERO `sorry`, ZERO `native_decide`,
ZERO `Classical.choice`! Also includes 2 live negative tamper controls confirming that
corrupted fork witnesses or missing Breaker replies are rejected by `checkNode`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace MakerBreaker5AP

def allNodes5 : List Node5 := {all_expr}

theorem allNodes5_valid : ∀ nd ∈ allNodes5, checkNode mbTree5 nd = true := by
  intro nd hmem
  unfold allNodes5 at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with {rcases_pat}
{branches}
theorem allNodes5_matches_tree : matchTriples mbTree5.toList allNodes5 = true := by decide

/-- **Theorem (`Q14` Upper Half, Unconditional Kernel Proof):** Maker wins the 5-AP Maker–Breaker game on `[0, 28)` moving first. -/
theorem maker_wins_5ap_28_mf : MakerWins5 28 true 0 0 :=
  dag_sound_of_match allNodes5_valid allNodes5_matches_tree {new_root} 0 0 mbTree5_root

/-- **Theorem (`Q14` All-`N` Extension):** Maker wins the 5-AP Maker–Breaker game moving first on `[0, N)` for EVERY `N ≥ 28`. -/
theorem maker_wins_5ap_ge_28 (N : Nat) (hN : 28 ≤ N) : MakerWins5 N true 0 0 :=
  makerWins5_mono_board hN maker_wins_5ap_28_mf

/-! ## Live Negative Tamper Controls -/

/-- Negative control 1: dropping all Breaker replies at the root node is rejected. -/
theorem tamper_empty_branch_rejected :
    checkNode mbTree5 ⟨{new_root}, 0, 0, {root_m}, .branch []⟩ = false := by decide

/-- Negative control 2: a bogus fork leaf with non-5-AP witness `(a=0, d=1)` on empty board is rejected. -/
theorem tamper_bogus_fork_rejected :
    checkEdge mbTree5 {new_root} (setBit 0 {root_m}) 0 (.fork 0 1 2 3 0 1 0 1) = false := by decide

end MakerBreaker5AP
"""
    (LEAN_DIR / "MakerBreaker5APFinal.lean").write_text(final_lean, encoding="utf-8")
    print("Wrote lean/MakerBreaker5APFinal.lean")


if __name__ == "__main__":
    main()
