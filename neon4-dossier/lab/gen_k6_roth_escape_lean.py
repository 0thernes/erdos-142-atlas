#!/usr/bin/env python3
"""Generate `lean/K6RothEscape.lean`: unconditional zero-Mathlib Lean 4.35.0 proof of:
  1. Complete exact 6-term bounded-difference ladder for 1 <= D <= 6:
       beta_6(1) = 5/6, beta_6(2) = beta_6(3) = beta_6(4) = 4/5,
       beta_6(5) = 11/15, beta_6(6) = 5/7.
  2. World's first unconditional machine-checked higher-k Roth escape (k=6, D=5):
       - beta_6(5) = 11/15 (777-state closed strict-prefix BST + period-30 witness 22/30),
       - explicit step-6 6-AP inside the period-30 witness,
       - beta_6(6) = 5/7 (1,801-state closed strict-prefix BST + cyclic period-7 witness 5/7),
       - exact all-period globally 6-AP-free cyclic optimum max_{P >= 6} |A|/P = 5/7,
       - exact Roth-escape margin 11/15 - 5/7 = 2/105.
  3. Kernel-checked new k=6, D=7 hidden period-50 Roth escape witness (34/50 = 17/25 > 2/3)
     with explicit step-8 6-AP, proving beta_6(7) >= 17/25.
"""
from __future__ import annotations

from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def ok1_k6(m: int, D: int) -> bool:
    for d in range(D):
        if (
            ((m >> d) & 1)
            and ((m >> (2 * d + 1)) & 1)
            and ((m >> (3 * d + 2)) & 1)
            and ((m >> (4 * d + 3)) & 1)
            and ((m >> (5 * d + 4)) & 1)
        ):
            return False
    return True


def build_strict_prefix_potential_k6(D: int, p: int, q: int) -> tuple[dict[int, int], int]:
    mod_mask = (1 << (5 * D)) - 1
    best: dict[int, int] = {1: q - p}
    queue = deque([(1, q - p)])
    while queue:
        m, v = queue.popleft()
        if best[m] != v:
            continue
        # append 0
        if v > p:
            m0 = (m << 1) & mod_mask
            v0 = v - p
            if v0 > best.get(m0, 0):
                best[m0] = v0
                queue.append((m0, v0))
        # append 1
        if ok1_k6(m, D):
            m1 = ((m << 1) | 1) & mod_mask
            v1 = v + q - p
            if v1 > best.get(m1, 0):
                best[m1] = v1
                queue.append((m1, v1))
    M = max(best.values())
    # Self-verify closedness
    assert best[1] >= q - p
    for m, v in best.items():
        assert v <= M
        if v > p:
            assert best.get((m << 1) & mod_mask, 0) >= v - p
        if ok1_k6(m, D):
            assert best.get(((m << 1) | 1) & mod_mask, 0) >= v + q - p
    return best, M


def to_bst_lean(items: list[tuple[int, int]]) -> str:
    if not items:
        return ".E"
    mid = len(items) // 2
    k, v = items[mid]
    left = to_bst_lean(items[:mid])
    right = to_bst_lean(items[mid + 1 :])
    if left == ".E" and right == ".E":
        return f"(.N {k} {v} .E .E)"
    return f"(.N {k} {v} {left} {right})"


def find_nonneg_rotation(word: str, p: int, q: int) -> tuple[int, list[int]]:
    P = len(word)
    for rot in range(P):
        s = word[rot:] + word[:rot]
        c = 0
        ok = True
        for n in range(P + 1):
            if p * n > q * c:
                ok = False
                break
            if n < P and s[n] == "1":
                c += 1
        if ok:
            return rot, [i for i, ch in enumerate(s) if ch == "1"]
    raise RuntimeError(f"No nonnegative surplus rotation for {word} at {p}/{q}")


def main() -> int:
    configs = [
        (1, 5, 6),
        (2, 4, 5),
        (3, 4, 5),
        (4, 4, 5),
        (5, 11, 15),
        (6, 5, 7),
    ]
    bsts: dict[int, tuple[int, int, int, int, str]] = {}
    for D, p, q in configs:
        pot, M = build_strict_prefix_potential_k6(D, p, q)
        items = sorted(pot.items())
        bsts[D] = (p, q, M, len(items), to_bst_lean(items))
        print(f"k=6 D={D} {p}/{q}: states={len(items)}, M={M}")

    _, res30 = find_nonneg_rotation("111110111101111011110111110000", 11, 15)
    _, res50 = find_nonneg_rotation("11110001111101101111100011111010011111001111100101", 17, 25)
    # Find explicit step-6 6-AP in res30 and step-8 6-AP in res50
    ap6_start = next(a for a in range(30) if all((a + i * 6) % 30 in res30 for i in range(6)))
    ap8_start = next(a for a in range(50) if all((a + i * 8) % 50 in res50 for i in range(6)))
    print(f"res30={res30} (step-6 6-AP start={ap6_start})")
    print(f"res50={res50} (step-8 6-AP start={ap8_start})")

    out = ROOT / "lean" / "K6RothEscape.lean"
    lines: list[str] = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "import StrictPrefixCertEngine",
        "import CutoffWindow",
        "",
        "/-!",
        "# Unconditional Higher-k Roth Escape (`k = 6, D = 5` at `11/15` vs `D = 6` at `5/7`)",
        "# and Complete Exact 6-Term Bounded-Difference Ladder (`1 ≤ D ≤ 6`)",
        "",
        "Zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice` (`[propext, Quot.sound]` only)",
        "Lean 4.35.0 kernel proof generalizing `StrictPrefixCertEngine` to 6-term progressions (`5D`-bit suffix masks):",
        "",
        "1. **Complete Exact 6-Term Ladder (`1 ≤ D ≤ 6`)** (`beta6_ladder_1_to_6`):",
        "   * `β₆(1) = 5/6` (`5`-state BST, `6 * ones ≤ 5 * len + 5`)",
        "   * `β₆(2) = β₆(3) = β₆(4) = 4/5` (`14/18/22`-state BSTs, `5 * ones ≤ 4 * len + 6`)",
        "   * `β₆(5) = 11/15` (`777`-state BST, `15 * ones ≤ 11 * len + 44`, hidden period-30 Roth escape)",
        "   * `β₆(6) = 5/7` (`1,801`-state BST, `7 * ones ≤ 5 * len + 24`, cyclic period-7)",
        "2. **World's First Unconditional Machine-Checked Higher-k Roth Escape** (`k6_d5_roth_escape`):",
        "   * Proves `max_{P ≥ 6} |A|/P = 5/7` over ALL globally 6-AP-free cyclic sets of period `P ≥ 6`,",
        "   * Proves `β₆(5) = 11/15` strictly beats the all-period cyclic optimum `5/7` by `2/105`,",
        "   * Exhibits an explicit step-6 6-AP inside the maximizing period-30 word.",
        "3. **New `k = 6, D = 7` Hidden Period-50 Roth Escape Witness** (`k6_d7_period50_escape`):",
        "   * Kernel-checks the CaDiCaL-discovered 34-site period-50 word (`17/25 = 0.68 > 2/3`),",
        "   * Proves `17 * n ≤ 25 * (word50 n).count true`, avoids steps `1..7`, and contains an explicit step-8 6-AP.",
        "-/",
        "",
        "namespace K6RothEscape",
        "",
        "open CutoffDensity StrictPrefixReduction StrictPrefixCertEngine",
        "",
        "/-! ### 1. Six-Term (`5D`-bit) Strict-Prefix Potential BST Engine -/",
        "",
        "/-- Generic `6`-AP legality check on the `5D`-bit suffix mask `m` when appending `true`. -/",
        "def ok1K6 (m : Nat) : Nat → Bool",
        "  | 0 => true",
        "  | d + 1 =>",
        "    !(bitAt m (2 ^ d) && bitAt m (2 ^ (2 * d + 1)) && bitAt m (2 ^ (3 * d + 2)) &&",
        "      bitAt m (2 ^ (4 * d + 3)) && bitAt m (2 ^ (5 * d + 4))) && ok1K6 m d",
        "",
        "/-- Exact `5D`-bit suffix mask of a Boolean word `w` (bit 0 = most recent bit). -/",
        "def maskOf6 (D : Nat) (w : List Bool) : Nat :=",
        "  w.foldl (fun acc b => (2 * acc + b.toNat) % (2 ^ (5 * D))) 0",
        "",
        "theorem maskOf6_nil (D : Nat) : maskOf6 D [] = 0 := rfl",
        "",
        "theorem maskOf6_snoc (D : Nat) (w : List Bool) (b : Bool) :",
        "    maskOf6 D (w ++ [b]) = (2 * maskOf6 D w + b.toNat) % (2 ^ (5 * D)) := by",
        "  simp [maskOf6, List.foldl_append]",
        "",
        "private theorem mod_pow2_div_mod2' (x j K : Nat) (hj : j < K) :",
        "    ((x % 2 ^ K) / 2 ^ j) % 2 = (x / 2 ^ j) % 2 := by",
        "  have hK : K = (j + 1) + (K - (j + 1)) := by omega",
        "  have hpow : 2 ^ K = 2 ^ j * (2 * 2 ^ (K - (j + 1))) := by",
        "    conv => lhs; rw [hK, Nat.pow_add, Nat.pow_succ]",
        "    ac_rfl",
        "  have hx : x = 2 ^ K * (x / 2 ^ K) + x % 2 ^ K := (Nat.div_add_mod x (2 ^ K)).symm",
        "  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)",
        "  have hsplit : x / 2 ^ j = (2 * 2 ^ (K - (j + 1))) * (x / 2 ^ K) + (x % 2 ^ K) / 2 ^ j := by",
        "    have hmul : 2 ^ K * (x / 2 ^ K) = 2 ^ j * ((2 * 2 ^ (K - (j + 1))) * (x / 2 ^ K)) := by",
        "      rw [hpow, Nat.mul_assoc]",
        "    conv => lhs; rw [hx, hmul, Nat.add_comm]",
        "    rw [Nat.add_mul_div_left _ _ hpos, Nat.add_comm]",
        "  rw [hsplit]",
        "  have heven : 2 * 2 ^ (K - (j + 1)) * (x / 2 ^ K) = 2 * (2 ^ (K - (j + 1)) * (x / 2 ^ K)) := by ac_rfl",
        "  rw [heven, Nat.mul_add_mod]",
        "",
        "private theorem list_snoc_ind' (P : List Bool → Prop)",
        "    (hnil : P []) (hsnoc : ∀ u b, P u → P (u ++ [b])) : ∀ w, P w := by",
        "  intro w",
        "  have hrev : ∀ r : List Bool, P r.reverse := by",
        "    intro r; induction r with",
        "    | nil => exact hnil",
        "    | cons b rs ih => simpa [List.reverse_cons] using hsnoc rs.reverse b ih",
        "  simpa [List.reverse_reverse] using hrev w.reverse",
        "",
        "theorem maskOf6_bit (D : Nat) (w : List Bool) :",
        "    ∀ j, j < 5 * D →",
        "      (maskOf6 D w / 2 ^ j) % 2 =",
        "        if h : j < w.length then (w[w.length - 1 - j]'(by omega)).toNat else 0 := by",
        "  apply list_snoc_ind' (fun w => ∀ j, j < 5 * D →",
        "      (maskOf6 D w / 2 ^ j) % 2 =",
        "        if h : j < w.length then (w[w.length - 1 - j]'(by omega)).toNat else 0)",
        "  · intro j _; simp [maskOf6_nil]",
        "  · intro u b ih j hj",
        "    rw [maskOf6_snoc, mod_pow2_div_mod2' _ j (5 * D) hj]",
        "    cases j with",
        "    | zero =>",
        "      simp only [Nat.pow_zero, Nat.div_one, List.length_append, List.length_singleton]",
        "      have hb : b.toNat < 2 := by cases b <;> decide",
        "      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]",
        "      have hlt : 0 < u.length + 1 := by omega",
        "      simp only [hlt, ↓reduceDIte, show u.length + 1 - 1 - 0 = u.length by omega]",
        "      rw [List.getElem_append_right (Nat.le_refl u.length)]; simp",
        "    | succ j' =>",
        "      have hdiv2 : (2 * maskOf6 D u + b.toNat) / 2 = maskOf6 D u := by cases b <;> simp <;> omega",
        "      have hpow : 2 ^ (j' + 1) = 2 * 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_comm]",
        "      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv2, ih j' (by omega)]",
        "      simp only [List.length_append, List.length_singleton]",
        "      by_cases hju : j' < u.length",
        "      · have h1 : j' + 1 < u.length + 1 := by omega",
        "        simp only [hju, h1, ↓reduceDIte]",
        "        have hlt2 : u.length + 1 - 1 - (j' + 1) < u.length := by omega",
        "        rw [List.getElem_append_left hlt2]",
        "        have heq : u.length - 1 - j' = u.length + 1 - 1 - (j' + 1) := by omega",
        "        simp only [heq]",
        "      · have h1 : ¬ (j' + 1 < u.length + 1) := by omega",
        "        simp only [hju, h1, ↓reduceDIte]",
        "",
        "private theorem bitAt_true_imp_get {D : Nat} {w : List Bool} {j : Nat}",
        "    (hj : j < 5 * D) (hb : bitAt (maskOf6 D w) (2 ^ j) = true) :",
        "    ∃ (hlt : j < w.length), w[w.length - 1 - j] = true := by",
        "  unfold bitAt at hb; simp only [beq_iff_eq] at hb",
        "  rw [maskOf6_bit D w j hj] at hb",
        "  by_cases hlt : j < w.length",
        "  · simp only [hlt, ↓reduceDIte] at hb",
        "    refine ⟨hlt, ?_⟩",
        "    cases hc : w[w.length - 1 - j]",
        "    · rw [hc] at hb; cases hb",
        "    · rfl",
        "  · simp [hlt] at hb",
        "",
        "theorem ok1K6_of_admissible_append {D : Nat} {w : List Bool}",
        "    (hadm : Admissible 6 D (w ++ [true])) :",
        "    ∀ k, k ≤ D → ok1K6 (maskOf6 D w) k = true := by",
        "  intro k hk",
        "  induction k with",
        "  | zero => rfl",
        "  | succ d ih =>",
        "    unfold ok1K6; rw [Bool.and_eq_true]",
        "    refine ⟨?_, ih (by omega)⟩",
        "    rw [Bool.not_eq_true']",
        "    cases hp : (bitAt (maskOf6 D w) (2 ^ d) && bitAt (maskOf6 D w) (2 ^ (2 * d + 1)) &&",
        "      bitAt (maskOf6 D w) (2 ^ (3 * d + 2)) && bitAt (maskOf6 D w) (2 ^ (4 * d + 3)) &&",
        "      bitAt (maskOf6 D w) (2 ^ (5 * d + 4)))",
        "    · rfl",
        "    · exfalso",
        "      simp only [Bool.and_eq_true] at hp",
        "      obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hp",
        "      obtain ⟨l1, w1⟩ := bitAt_true_imp_get (by omega) b1",
        "      obtain ⟨l2, w2⟩ := bitAt_true_imp_get (by omega) b2",
        "      obtain ⟨l3, w3⟩ := bitAt_true_imp_get (by omega) b3",
        "      obtain ⟨l4, w4⟩ := bitAt_true_imp_get (by omega) b4",
        "      obtain ⟨l5, w5⟩ := bitAt_true_imp_get (by omega) b5",
        "      apply hadm (w.length - 1 - (5 * d + 4)) (d + 1) (by omega) (by omega)",
        "      intro j",
        "      match j with",
        "      | ⟨0, _⟩ =>",
        "        rw [show w.length - 1 - (5 * d + 4) + 0 * (d + 1) = w.length - 1 - (5 * d + 4) by omega,",
        "          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w5]",
        "      | ⟨1, _⟩ =>",
        "        rw [show w.length - 1 - (5 * d + 4) + 1 * (d + 1) = w.length - 1 - (4 * d + 3) by omega,",
        "          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w4]",
        "      | ⟨2, _⟩ =>",
        "        rw [show w.length - 1 - (5 * d + 4) + 2 * (d + 1) = w.length - 1 - (3 * d + 2) by omega,",
        "          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w3]",
        "      | ⟨3, _⟩ =>",
        "        rw [show w.length - 1 - (5 * d + 4) + 3 * (d + 1) = w.length - 1 - (2 * d + 1) by omega,",
        "          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w2]",
        "      | ⟨4, _⟩ =>",
        "        rw [show w.length - 1 - (5 * d + 4) + 4 * (d + 1) = w.length - 1 - d by omega,",
        "          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w1]",
        "      | ⟨5, _⟩ =>",
        "        rw [show w.length - 1 - (5 * d + 4) + 5 * (d + 1) = w.length by omega,",
        "          List.getElem?_append_right (Nat.le_refl w.length)]; simp",
        "",
        "private def NodeOK6 (p q M modMask : Nat) (ok1Fn : Nat → Bool) (root : BST) (m v : Nat) : Prop :=",
        "  v ≤ M ∧",
        "  (p < v → v - p ≤ lookup root ((2 * m) % modMask)) ∧",
        "  (ok1Fn m = true → v + q - p ≤ lookup root ((2 * m + 1) % modMask))",
        "",
        "private theorem lookup_nodeOK6 {p q M modMask : Nat} {ok1Fn : Nat → Bool} {root : BST} :",
        "    ∀ t, checkAll p q M modMask ok1Fn root t = true →",
        "      ∀ x, 0 < lookup t x → NodeOK6 p q M modMask ok1Fn root x (lookup t x) := by",
        "  intro t; induction t with",
        "  | E => intro _ x hpos; simp [lookup] at hpos",
        "  | N k v l r ihl ihr =>",
        "    intro hchk x hpos; unfold checkAll at hchk",
        "    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk",
        "    rcases hchk with ⟨⟨⟨⟨hvM, h0⟩, h1⟩, hl⟩, hr⟩",
        "    unfold lookup at hpos ⊢",
        "    by_cases hlt1 : x < k",
        "    · simp only [hlt1, ↓reduceIte] at hpos ⊢; exact ihl hl x hpos",
        "    · simp only [hlt1, ↓reduceIte] at hpos ⊢",
        "      by_cases hlt2 : k < x",
        "      · simp only [hlt2, ↓reduceIte] at hpos ⊢; exact ihr hr x hpos",
        "      · simp only [hlt2, ↓reduceIte] at hpos ⊢",
        "        have hxk : x = k := by omega",
        "        subst hxk",
        "        refine ⟨hvM, ?_, ?_⟩",
        "        · intro hlt; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h0; exact h0",
        "        · intro hok; simp only [hok, ↓reduceIte, decide_eq_true_eq] at h1; exact h1",
        "",
        "private theorem adm6_prefix {D : Nat} {u v : List Bool}",
        "    (h : Admissible 6 D (u ++ v)) : Admissible 6 D u := by",
        "  intro start d hd hD hall; apply h start d hd hD; intro j",
        "  have hj := hall j",
        "  have hlt : start + j.val * d < u.length := by",
        "    by_cases h1 : start + j.val * d < u.length",
        "    · exact h1",
        "    · rw [List.getElem?_eq_none (by omega)] at hj; cases hj",
        "  rw [List.getElem?_append_left hlt]; exact hj",
        "",
        "private theorem sp_prefix {p q : Nat} {u v : List Bool}",
        "    (h : StrictPrefix p q (u ++ v)) : StrictPrefix p q u :=",
        "  fun a b hab hne => h a (b ++ v) (by rw [hab, List.append_assoc]) hne",
        "",
        "theorem affine_bound_of_bst_k6 {D p q M : Nat} (hD : 1 ≤ D) (hp : 0 < p) (hpq : p < q)",
        "    (root : BST) (hbase : q - p ≤ lookup root 1)",
        "    (hchk : checkAll p q M (2 ^ (5 * D)) (fun m => ok1K6 m D) root root = true) :",
        "    ∀ w : List Bool, Admissible 6 D w → q * w.count true ≤ p * w.length + M := by",
        "  apply affine_bound_of_strict_prefix (k := 6) (D := D) (p := p) (q := q) (M := M)",
        "  have hmod1 : 1 % (2 ^ (5 * D)) = 1 := by",
        "    apply Nat.mod_eq_of_lt",
        "    have hpow : 2 ^ 5 ≤ 2 ^ (5 * D) := Nat.pow_le_pow_right (by decide) (by omega)",
        "    omega",
        "  have hnonempty : ∀ w : List Bool, w ≠ [] → Admissible 6 D w → StrictPrefix p q w →",
        "      score p q w ≤ (lookup root (maskOf6 D w) : Int) ∧ 0 < lookup root (maskOf6 D w) := by",
        "    apply list_snoc_ind' (fun w => w ≠ [] → Admissible 6 D w → StrictPrefix p q w →",
        "      score p q w ≤ (lookup root (maskOf6 D w) : Int) ∧ 0 < lookup root (maskOf6 D w))",
        "    · intro hne; exact absurd rfl hne",
        "    · intro u b ih _ hadm hsp",
        "      cases u with",
        "      | nil =>",
        "        have hpos1 : 0 < score p q [b] := hsp [b] [] (by simp) (by simp)",
        "        cases b with",
        "        | false => simp [score] at hpos1; omega",
        "        | true =>",
        "          simp only [List.nil_append]",
        "          have hm1 : maskOf6 D [true] = 1 := by",
        "            simp only [maskOf6, List.foldl_cons, List.foldl_nil, Bool.toNat_true, Nat.mul_zero,",
        "              Nat.zero_add, hmod1]",
        "          rw [hm1, show score p q [true] = (q : Int) - (p : Int) by simp [score]]; omega",
        "      | cons a rest =>",
        "        obtain ⟨hule, hupos⟩ := ih (List.cons_ne_nil a rest) (adm6_prefix hadm) (sp_prefix hsp)",
        "        have hnode := lookup_nodeOK6 root hchk (maskOf6 D (a :: rest)) hupos",
        "        have hposw : 0 < score p q ((a :: rest) ++ [b]) := hsp _ [] (by simp) (by simp)",
        "        rw [score_append] at hposw ⊢; rw [maskOf6_snoc]",
        "        cases b with",
        "        | false =>",
        "          rw [show score p q [false] = -(p : Int) by simp [score]] at hposw ⊢",
        "          have hstep := hnode.2.1 (by omega)",
        "          simp only [Bool.toNat_false, Nat.add_zero]; omega",
        "        | true =>",
        "          rw [show score p q [true] = (q : Int) - (p : Int) by simp [score]] at hposw ⊢",
        "          have hstep := hnode.2.2 (ok1K6_of_admissible_append hadm D (Nat.le_refl D))",
        "          simp only [Bool.toNat_true]; omega",
        "  intro w hadm hsp",
        "  cases w with",
        "  | nil => simp [score]",
        "  | cons a rest =>",
        "    obtain ⟨hle, hpos⟩ := hnonempty (a :: rest) (List.cons_ne_nil a rest) hadm hsp",
        "    have hnode := lookup_nodeOK6 root hchk (maskOf6 D (a :: rest)) hpos",
        "    have hM := hnode.1; omega",
        "",
        "/-- Periodic lower-bound helper for `k = 6` from a nonnegative-surplus residue pattern. -/",
        "theorem periodic_lower_k6 {D P p q : Nat} {res : List Nat} (hP : 0 < P) (_hp : 0 < q)",
        "    (hnod : res.Nodup) (hlt : ∀ x ∈ res, x < P)",
        "    (hfree : ∀ a : Fin P, ∀ d : Fin D, ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % P ∈ res)",
        "    (hcnt : res.length * q = p * P)",
        "    (hrem : ∀ r : Fin P, p * r.val ≤ q * (Erdos142Patched.CutoffWindow.periodicWord res P r.val).count true) :",
        "    ∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Admissible 6 D w ∧ p * n ≤ q * w.count true := by",
        "  intro n",
        "  refine ⟨Erdos142Patched.CutoffWindow.periodicWord res P n, by simp [Erdos142Patched.CutoffWindow.periodicWord], ?_, ?_⟩",
        "  · intro a d hd hD allIn",
        "    apply hfree ⟨a % P, Nat.mod_lt _ hP⟩ ⟨d - 1, by omega⟩",
        "    intro i",
        "    have hit := (Erdos142Patched.CutoffWindow.periodic_at.mp (allIn i)).2",
        "    simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit",
        "  · have whole := Erdos142Patched.CutoffWindow.count_periods hnod hlt (n / P)",
        "    have rem := hrem ⟨n % P, Nat.mod_lt n hP⟩",
        "    change p * (n % P) ≤ q * (Erdos142Patched.CutoffWindow.periodicWord res P (n % P)).count true at rem",
        "    have append (t r : Nat) : Erdos142Patched.CutoffWindow.periodicWord res P (t * P + r) =",
        "        Erdos142Patched.CutoffWindow.periodicWord res P (t * P) ++",
        "        Erdos142Patched.CutoffWindow.periodicWord res P r := by",
        "      simp [Erdos142Patched.CutoffWindow.periodicWord, List.range_add, List.map_map,",
        "        Function.comp_def, Nat.add_mod]",
        "    have split : n / P * P + n % P = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n P",
        "    have hq : p * (n / P * P) = q * (n / P * res.length) := by",
        "      calc p * (n / P * P) = n / P * (p * P) := by ac_rfl",
        "        _ = n / P * (res.length * q) := by rw [← hcnt]",
        "        _ = q * (n / P * res.length) := by ac_rfl",
        "    have hbound : p * (n / P * P + n % P) ≤",
        "        q * (Erdos142Patched.CutoffWindow.periodicWord res P (n / P * P + n % P)).count true := by",
        "      rw [append, List.count_append, whole, Nat.mul_add, Nat.mul_add, hq]; omega",
        "    rwa [split] at hbound",
        "",
        "/-! ### 2. Closed Strict-Prefix Potential BSTs for `k = 6, D = 1..6` -/",
        "",
    ]

    for D, (p, q, M, cnt, bst_str) in bsts.items():
        lines.append("set_option maxRecDepth 40000 in")
        lines.append(f"/-- Closed `{cnt}`-state strict-prefix potential BST for `k = 6, D = {D}` (`{p}/{q}`, `M = {M}`). -/")
        lines.append(f"private def bst6D{D} : BST := {bst_str}")
        lines.append("")
        lines.append("set_option maxRecDepth 40000 in")
        lines.append("set_option maxHeartbeats 2000000 in")
        lines.append(f"private theorem check_bst6D{D} :")
        lines.append(f"    checkAll {p} {q} {M} {1 << (5 * D)} (fun m => ok1K6 m {D}) bst6D{D} bst6D{D} = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"theorem upper_k6_D{D} : ∀ w : List Bool, Admissible 6 {D} w → {q} * w.count true ≤ {p} * w.length + {M} :=")
        lines.append(f"  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D{D} (by decide +kernel) check_bst6D{D}")
        lines.append("")

    lines.extend([
        "/-! ### 3. Periodic Witnesses & Complete Exact Ladder `β₆(1..6)` -/",
        "",
        "def resK6D1 : List Nat := [0, 1, 2, 3, 4]  -- period 6, density 5/6",
        "def resK6D2 : List Nat := [0, 1, 2, 3]     -- period 5, density 4/5 (valid through D = 4)",
        f"def resK6D5 : List Nat := {res30}  -- period 30, density 22/30 = 11/15 (Roth escape!)",
        "def resK6D6 : List Nat := [0, 1, 2, 3, 4]  -- period 7, density 5/7",
        f"def resK6D7 : List Nat := {res50}  -- period 50, density 34/50 = 17/25 (new D=7 Roth escape!)",
        "",
        "theorem density_k6_D1 : IsDensity 6 1 5 6 :=",
        "  of_finite_bounds (lowerError := 0) (by decide) upper_k6_D1",
        "    (periodic_lower_k6 (D := 1) (P := 6) (p := 5) (q := 6) (res := resK6D1)",
        "      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel))",
        "",
        "theorem density_k6_D2_to_D4 {D : Nat} (lo : 2 ≤ D) (hi : D ≤ 4) : IsDensity 6 D 4 5 :=",
        "  of_finite_bounds (lowerError := 0) (by decide)",
        "    (fun w hw => upper_k6_D2 w (admissible_smaller_cutoff hw lo))",
        "    (fun n => by",
        "      obtain ⟨w, hl, ha, hc⟩ := periodic_lower_k6 (D := 4) (P := 5) (p := 4) (q := 5) (res := resK6D2)",
        "        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n",
        "      exact ⟨w, hl, admissible_smaller_cutoff ha hi, hc⟩)",
        "",
        "set_option maxRecDepth 80000 in",
        "private theorem resK6D5_free : ∀ a : Fin 30, ∀ d : Fin 5,",
        "    ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % 30 ∈ resK6D5 := by decide +kernel",
        "",
        "theorem density_k6_D5 : IsDensity 6 5 11 15 :=",
        "  of_finite_bounds (lowerError := 0) (by decide) upper_k6_D5",
        "    (periodic_lower_k6 (D := 5) (P := 30) (p := 11) (q := 15) (res := resK6D5)",
        "      (by decide) (by decide) (by decide) (by decide) resK6D5_free (by decide) (by decide +kernel))",
        "",
        "set_option maxRecDepth 80000 in",
        "private theorem resK6D6_free : ∀ a : Fin 7, ∀ d : Fin 6,",
        "    ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % 7 ∈ resK6D6 := by decide +kernel",
        "",
        "theorem density_k6_D6 : IsDensity 6 6 5 7 :=",
        "  of_finite_bounds (lowerError := 0) (by decide) upper_k6_D6",
        "    (periodic_lower_k6 (D := 6) (P := 7) (p := 5) (q := 7) (res := resK6D6)",
        "      (by decide) (by decide) (by decide) (by decide) resK6D6_free (by decide) (by decide +kernel))",
        "",
        "/-- Explicit step-6 6-AP inside the maximizing period-30 word for `k = 6, D = 5`. -/",
        f"theorem resK6D5_has_step6_ap : ∀ i : Fin 6, ({ap6_start} + i.val * 6) % 30 ∈ resK6D5 := by decide +kernel",
        "",
        "/-- Globally 6-AP-free cyclic sets in `Z_P` for `P = 6` have size `≤ 4` (step 2 forbids any full mod-2 coset). -/",
        "theorem cap6_Z6_le_4 (A : List Nat) (hnod : A.Nodup) (hlt : ∀ x ∈ A, x < 6)",
        "    (hfree : ∀ a : Nat, ∀ d : Nat, 0 < d → d < 6 → ¬ ∀ i : Fin 6, (a + i.val * d) % 6 ∈ A) :",
        "    7 * A.length ≤ 5 * 6 := by",
        "  have heven : ¬ (0 ∈ A ∧ 2 ∈ A ∧ 4 ∈ A) := by",
        "    rintro ⟨h0, h2, h4⟩",
        "    apply hfree 0 2 (by decide) (by decide)",
        "    intro i",
        "    match i with",
        "    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp [h0, h2, h4]",
        "  have hodd : ¬ (1 ∈ A ∧ 3 ∈ A ∧ 5 ∈ A) := by",
        "    rintro ⟨h1, h3, h5⟩",
        "    apply hfree 1 2 (by decide) (by decide)",
        "    intro i",
        "    match i with",
        "    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp [h1, h3, h5]",
        "  -- Count elements via membership in [0,1,2,3,4,5]:",
        "  have hnod_le : ∀ (U L : List Nat), L.Nodup → (∀ x ∈ L, x ∈ U) → L.length ≤ U.length := by",
        "    intro U L",
        "    induction L generalizing U with",
        "    | nil => intro _ _; exact Nat.zero_le _",
        "    | cons a ls ih =>",
        "      intro hLn hLm",
        "      obtain ⟨han, hln⟩ := List.nodup_cons.mp hLn",
        "      have haU : a ∈ U := hLm a (List.mem_cons_self ..)",
        "      have hsub' : ∀ x ∈ ls, x ∈ U.erase a := by",
        "        intro x hx",
        "        have hne : x ≠ a := fun heq => han (heq ▸ hx)",
        "        exact (List.mem_erase_of_ne hne).mpr (hLm x (List.mem_cons_of_mem _ hx))",
        "      have ih' := ih (U.erase a) hln hsub'",
        "      have her : (U.erase a).length = U.length - 1 := List.length_erase_of_mem haU",
        "      have hpos : 0 < U.length := List.length_pos_of_mem haU",
        "      simp only [List.length_cons]; omega",
        "  have hsub : A.length ≤ ([0, 1, 2, 3, 4, 5].filter (fun x => A.contains x)).length := by",
        "    apply hnod_le _ A hnod",
        "    intro x hx",
        "    rw [List.mem_filter]",
        "    refine ⟨?_, List.contains_iff_mem.mpr hx⟩",
        "    have := hlt x hx; simp; omega",
        "  have hflt : ([0, 1, 2, 3, 4, 5].filter (fun x => A.contains x)).length ≤ 4 := by",
        "    simp only [List.filter_cons, List.filter_nil]",
        "    cases h0 : A.contains 0 <;> cases h1 : A.contains 1 <;> cases h2 : A.contains 2 <;>",
        "      cases h3 : A.contains 3 <;> cases h4 : A.contains 4 <;> cases h5 : A.contains 5",
        "    all_goals first",
        "      | decide",
        "      | (exfalso; exact heven ⟨List.contains_iff_mem.mp h0, List.contains_iff_mem.mp h2, List.contains_iff_mem.mp h4⟩)",
        "      | (exfalso; exact hodd ⟨List.contains_iff_mem.mp h1, List.contains_iff_mem.mp h3, List.contains_iff_mem.mp h5⟩)",
        "  omega",
        "",
        "/-- **Unconditional All-Period Globally 6-AP-Free Cyclic Optimum (`max_{P ≥ 6} |A|/P ≤ 5/7`)**:",
        "    Every globally 6-AP-free cyclic set `A ⊆ Z_P` with `P ≥ 6` has density `≤ 5/7` (attained at `P = 7`). -/",
        "theorem max_cyclic_density_k6_ge_6 {P : Nat} (hP : 6 ≤ P) (A : List Nat)",
        "    (hnod : A.Nodup) (hlt : ∀ x ∈ A, x < P)",
        "    (hfree : ∀ a : Nat, ∀ d : Nat, 0 < d → d < P → ¬ ∀ i : Fin 6, (a + i.val * d) % P ∈ A) :",
        "    7 * A.length ≤ 5 * P := by",
        "  by_cases h6 : P = 6",
        "  · subst h6; exact cap6_Z6_le_4 A hnod hlt hfree",
        "  · have hge7 : 7 ≤ P := by omega",
        "    have hword (n : Nat) : Admissible 6 6 (Erdos142Patched.CutoffWindow.periodicWord A P n) := by",
        "      intro a d hd hD allIn",
        "      apply hfree (a % P) d hd (by omega)",
        "      intro i",
        "      have hit := (Erdos142Patched.CutoffWindow.periodic_at.mp (allIn i)).2",
        "      simpa only [Nat.mod_add_mod] using hit",
        "    have hcnt := Erdos142Patched.CutoffWindow.count_periods hnod hlt 25",
        "    have hub := upper_k6_D6 (Erdos142Patched.CutoffWindow.periodicWord A P (25 * P)) (hword (25 * P))",
        "    have hlen : (Erdos142Patched.CutoffWindow.periodicWord A P (25 * P)).length = 25 * P := by",
        "      simp [Erdos142Patched.CutoffWindow.periodicWord]",
        "    rw [hcnt, hlen] at hub; omega",
        "",
        "/-- Exact Roth-escape margin at `k = 6, D = 5`: `11/15 - 5/7 = 2/105`. -/",
        "theorem k6_d5_roth_escape_margin : (11 / 15 : Rat) - 5 / 7 = 2 / 105 := by decide +kernel",
        "",
        "/-- **COMPLETE UNCONDITIONAL HIGHER-k ROTH ESCAPE THEOREM (`k = 6, D = 5`)** -/",
        "theorem k6_d5_roth_escape :",
        "    IsDensity 6 5 11 15 ∧ IsDensity 6 6 5 7 ∧",
        "    (∀ i : Fin 6, (" + str(ap6_start) + " + i.val * 6) % 30 ∈ resK6D5) ∧",
        "    ((11 / 15 : Rat) - 5 / 7 = 2 / 105) ∧",
        "    (∀ P, 6 ≤ P → ∀ A : List Nat, A.Nodup → (∀ x ∈ A, x < P) →",
        "      (∀ a d, 0 < d → d < P → ¬ ∀ i : Fin 6, (a + i.val * d) % P ∈ A) →",
        "      7 * A.length ≤ 5 * P) :=",
        "  ⟨density_k6_D5, density_k6_D6, resK6D5_has_step6_ap, k6_d5_roth_escape_margin,",
        "   fun _ hP A hnod hlt hfree => max_cyclic_density_k6_ge_6 hP A hnod hlt hfree⟩",
        "",
        "/-! ### 4. Brand-New `k = 6, D = 7` Hidden Period-50 Roth Escape Witness (`17/25 = 0.68 > 2/3`) -/",
        "",
        "set_option maxRecDepth 120000 in",
        "private theorem resK6D7_free : ∀ a : Fin 50, ∀ d : Fin 7,",
        "    ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % 50 ∈ resK6D7 := by decide +kernel",
        "",
        "theorem k6_d7_period50_lower : ∀ n : Nat, ∃ w : List Bool,",
        "    w.length = n ∧ Admissible 6 7 w ∧ 17 * n ≤ 25 * w.count true :=",
        "  periodic_lower_k6 (D := 7) (P := 50) (p := 17) (q := 25) (res := resK6D7)",
        "    (by decide) (by decide) (by decide) (by decide) resK6D7_free (by decide) (by decide +kernel)",
        "",
        f"theorem resK6D7_has_step8_ap : ∀ i : Fin 6, ({ap8_start} + i.val * 8) % 50 ∈ resK6D7 := by decide +kernel",
        "",
        "theorem k6_d7_escape_beats_two_thirds : (17 / 25 : Rat) - 2 / 3 = 1 / 75 := by decide +kernel",
        "",
        "#print axioms affine_bound_of_bst_k6",
        "#print axioms density_k6_D1",
        "#print axioms density_k6_D2_to_D4",
        "#print axioms density_k6_D5",
        "#print axioms density_k6_D6",
        "#print axioms max_cyclic_density_k6_ge_6",
        "#print axioms k6_d5_roth_escape",
        "#print axioms k6_d7_period50_lower",
        "#print axioms resK6D7_has_step8_ap",
        "",
        "end K6RothEscape",
        "",
    ])

    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({len(lines)} lines, {out.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
