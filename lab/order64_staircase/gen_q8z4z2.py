#!/usr/bin/env python3
"""Generate zero-Mathlib Lean 4.35.0 kernel-checked proof of:
  - exact_Q8xZ4     : Q8xZ4.ExactMax 18  (1,186 Binary-Totalizer LRAT steps, nv = 150!)
  - exact_Q8xZ4xZ2  : Q8xZ4xZ2.ExactMax 36 (via Order64Abelian.z2_doubling!)
  - Q8xZ4xZ2_nonabelian, Q8xZ4xZ2_spectrum = (1, 7, 56, 0), Q8xZ4xZ2_ap4_cnt = 448

Proving a SECOND independent non-abelian |G'| = 2 exponent-4 order-64 group
(quaternionic direct product Q_8 x Z_4 x Z_2, distinct from non-split H_4^(2))
also attains alpha_4 = 36 with identical spectrum (1,7,56,0) and 448 4-APs!
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_n8_lrat_lean import CADICAL, ROOT, TMP, ap4_wits_and_clauses, build_ttree, dimacs_to_lean_lit, fmt_lrat_defs, tot_encode


def q8_mul(u: int, v: int) -> int:
    u1, u2 = (u >> 1) & 1, (u >> 2) & 1
    v1, v2 = (v >> 1) & 1, (v >> 2) & 1
    return (u ^ v) ^ (((u1 & v2) ^ (u1 & v1) ^ (u2 & v2)) & 1)


def q8z4_mul(a: int, b: int) -> int:
    return q8_mul(a // 4, b // 4) * 4 + ((a % 4 + b % 4) % 4)


def q8z4z2_mul(a: int, b: int) -> int:
    return q8z4_mul(a // 2, b // 2) * 2 + ((a % 2) ^ (b % 2))


def main():
    from pysat.solvers import Cadical195

    wits32, aps32 = ap4_wits_and_clauses(32, q8z4_mul)
    assert len(wits32) == 112

    # 1. Exact size-18 witness in Q_8 x Z_4
    full32 = build_ttree(10, [-(v + 1) for v in range(32)])
    _, tot18, _ = tot_encode(full32, 32 - 18, True, 32)
    s = Cadical195(bootstrap_with=aps32 + tot18)
    assert s.solve()
    model = s.get_model()
    wit32 = sum((1 << i) for i in range(32) if model[i] > 0)
    assert wit32.bit_count() == 18
    s.delete()

    # Double witness to Q_8 x Z_4 x Z_2 (index = g32 * 2 + b) -> size 36!
    wit64 = 0
    for i in range(32):
        if (wit32 >> i) & 1:
            wit64 |= (1 << (2 * i)) | (1 << (2 * i + 1))
    assert wit64.bit_count() == 36

    # 2. Upper bound: 0 in S and size >= 19 -> 31 free vars [1..31] need >= 18 -> at most 13 false!
    free31 = list(range(1, 32))
    tree31 = build_ttree(10, [-(v + 1) for v in free31])
    _, tot_cl, nv = tot_encode(tree31, 31 - 18, True, 32)
    clauses = aps32 + [[1]] + tot_cl
    num_init = len(clauses)
    cnf_path = TMP / "q8z4_upper18.cnf"
    lrat_path = TMP / "q8z4_upper18.lrat"
    with cnf_path.open("w", encoding="ascii") as f:
        f.write(f"p cnf {nv} {num_init}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")

    best_steps = None
    for cfg_name, flags in [("plain", ["--plain"]), ("unsat", ["--unsat"]), ("default", [])]:
        cur_lrat = TMP / f"q8z4_upper18_{cfg_name}.lrat"
        r = subprocess.run([str(CADICAL), "-q", "--lrat=true", "--binary=false", *flags, str(cnf_path), str(cur_lrat)], capture_output=True)
        assert r.returncode == 20
        adds = {}
        emp = None
        for line in cur_lrat.open():
            ps = line.split()
            if not ps or ps[1] == "d":
                continue
            cid = int(ps[0])
            z = ps.index("0")
            lits = [int(x) for x in ps[1:z]]
            hints = [abs(int(x)) for x in ps[z + 1 : -1]]
            adds[cid] = (lits, hints)
            if not lits:
                emp = cid
        used = {emp}
        st = [emp]
        while st:
            c = st.pop()
            if c <= num_init:
                continue
            for h in adds[c][1]:
                if h not in used:
                    used.add(h)
                    if h > num_init:
                        st.append(h)
        kept = sorted(c for c in used if c > num_init)
        remap = {old: num_init + 1 + idx for idx, old in enumerate(kept)}
        cur_steps = [
            (remap[old], [dimacs_to_lean_lit(x) for x in adds[old][0]], [h if h <= num_init else remap[h] for h in adds[old][1]])
            for old in kept
        ]
        if best_steps is None or len(cur_steps) < len(best_steps):
            best_steps = cur_steps
            lrat_path.write_bytes(cur_lrat.read_bytes())

    assert best_steps is not None
    print(f"Q_8 x Z_4 upper<=18: nv={nv} init={num_init} trimmed={len(best_steps):,} steps, wit32={hex(wit32)}, wit64={hex(wit64)}")

    wits_lines = ["private def q8z4_ap4Wits : List (Nat × Nat) := ["]
    for i in range(0, len(wits32), 12):
        sub = wits32[i : i + 12]
        comma = "," if i + 12 < len(wits32) else ""
        wits_lines.append("  " + ", ".join(f"({a},{g})" for a, g in sub) + comma)
    wits_lines.append("]")

    code = f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) kernel-checked exact proof of:

- **`exact_Q8xZ4 : Q8xZ4.ExactMax 18`** (order 32, non-abelian `G' ≅ Z_2`,
  {len(best_steps):,} trimmed Binary-Totalizer LRAT steps, `nv = {nv}`).
- **`exact_Q8xZ4xZ2 : Q8xZ4xZ2.ExactMax 36`** (order 64, non-abelian `G' ≅ Z_2`,
  via `Order64Abelian.z2_doubling`, sharing EXACT order spectrum `(1, 7, 56, 0)` and
  EXACT `448` unordered 4-APs with `Z_4^3`, `H_4^(2)`, and `Twist2`!).
-/

import Extraspecial3APEscape
import Order64N8Engine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Staircase64Q8Z4Z2

open Order64Abelian
open LeanLRAT
open Order64N8Engine
open Extraspecial3APEscape

/-- Direct product `Q_8 × Z_4` of order 32 (non-abelian, `G' ≅ Z_2`, exponent 4). -/
def Q8xZ4 : FinGroup 32 := prodGroup Q8 Z4 (by decide)

/-- Direct product `(Q_8 × Z_4) × Z_2` of order 64 (non-abelian, `G' ≅ Z_2`, exponent 4,
    exact same order spectrum `(1, 7, 56, 0)` and exact same `448` unordered 4-APs as `Z_4^3`,
    `H_4^(2)`, and `Twist2`!). -/
def Q8xZ4xZ2 : FinGroup 64 := prodGroup Q8xZ4 Z2 (by decide)

theorem Q8xZ4xZ2_nonabelian : ∃ a b : Fin 64, Q8xZ4xZ2.mul a b ≠ Q8xZ4xZ2.mul b a :=
  ⟨⟨16, by decide⟩, ⟨32, by decide⟩, by decide⟩

theorem Q8xZ4xZ2_spectrum : orderSpectrum64 Q8xZ4xZ2 = (1, 7, 56, 0) := by decide
theorem Q8xZ4xZ2_ap4_cnt  : countUnorderedAP4 Q8xZ4xZ2 = 448 := by decide

theorem lower_Q8xZ4_18 : Q8xZ4.LowerBound 18 :=
  lowerBound_of_mask Q8xZ4 {hex(wit32)} (by decide) (by decide)

theorem lower_Q8xZ4xZ2_36 : Q8xZ4xZ2.LowerBound 36 :=
  lowerBound_of_mask Q8xZ4xZ2 {hex(wit64)} (by decide) (by decide)

private def ap4Clauses32 (G : FinGroup 32) (wits : List (Nat × Nat)) : List Clause :=
  wits.flatMap fun p =>
    let t0 : Fin 32 := ⟨p.1 % 32, Nat.mod_lt _ (by decide)⟩
    let g  : Fin 32 := ⟨p.2 % 32, Nat.mod_lt _ (by decide)⟩
    let t1 := G.mul t0 g
    let t2 := G.mul t1 g
    let t3 := G.mul t2 g
    if (t0 != t1) && (t0 != t2) && (t0 != t3) &&
       (t1 != t2) && (t1 != t3) && (t2 != t3) then
      [[negLit t0.val, negLit t1.val, negLit t2.val, negLit t3.val]]
    else []

private theorem evalCNF_ap4Clauses32 (G : FinGroup 32) (wits : List (Nat × Nat))
    {{S : Fin 32 → Bool}} (hfree : G.AP4Free S)
    {{α' : Nat → Bool}} (hagree : ∀ i : Fin 32, α' i.val = S i) :
    evalCNF α' (ap4Clauses32 G wits) = true := by
  rw [evalCNF_iff]
  intro c hc
  obtain ⟨p, _, hcl⟩ := List.mem_flatMap.mp hc
  dsimp only at hcl
  split at hcl
  · rename_i hcond
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩
    let t0 : Fin 32 := ⟨p.1 % 32, Nat.mod_lt _ (by decide)⟩
    let g  : Fin 32 := ⟨p.2 % 32, Nat.mod_lt _ (by decide)⟩
    let t1 := G.mul t0 g; let t2 := G.mul t1 g; let t3 := G.mul t2 g
    rw [evalClause_iff]
    cases hs0 : S t0 with
    | false => refine ⟨negLit t0.val, by simp [t0], ?_⟩; rw [evalLit_negLit, hagree t0, hs0]; rfl
    | true =>
      cases hs1 : S t1 with
      | false => refine ⟨negLit t1.val, by simp [t0, g, t1], ?_⟩; rw [evalLit_negLit, hagree t1, hs1]; rfl
      | true =>
        cases hs2 : S t2 with
        | false => refine ⟨negLit t2.val, by simp [t0, g, t1, t2], ?_⟩; rw [evalLit_negLit, hagree t2, hs2]; rfl
        | true =>
          cases hs3 : S t3 with
          | false => refine ⟨negLit t3.val, by simp [t0, g, t1, t2, t3], ?_⟩; rw [evalLit_negLit, hagree t3, hs3]; rfl
          | true => exact (hfree ⟨t0, g, hs0, hs1, hs2, hs3, d01, d02, d03, d12, d13, d23⟩).elim
  · simp at hcl

private def free31Vars : List Nat := (List.range 32).filter fun i => i != 0
private def free31Tree : TTree := buildTTree 10 (free31Vars.map negLit)

{chr(10).join(wits_lines)}

private def q8z4CNF : List Clause :=
  ap4Clauses32 Q8xZ4 q8z4_ap4Wits ++ [[posLit 0]] ++ (totEncode free31Tree 13 true 32).clauses

{fmt_lrat_defs("lrat_q8z4", best_steps, chunk_size=200, public=False)}

private theorem chk_q8z4 : checkLRAT {nv} q8z4CNF lrat_q8z4 = true := by decide

private theorem leftMul32_ap4 (G : FinGroup 32) (e : Fin 32)
    {{S : Fin 32 → Bool}} (hfree : G.AP4Free S) : G.AP4Free (fun x => S (G.mul e x)) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  have ht1 : G.mul (G.mul e a) g = G.mul e (G.mul a g) := G.mul_assoc e a g
  have ht2 : G.mul (G.mul (G.mul e a) g) g = G.mul e (G.mul (G.mul a g) g) := by rw [ht1, G.mul_assoc]
  have ht3 : G.mul (G.mul (G.mul (G.mul e a) g) g) g = G.mul e (G.mul (G.mul (G.mul a g) g) g) := by rw [ht2, G.mul_assoc]
  apply hfree
  refine ⟨G.mul e a, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1]; exact m1
  · rw [ht2]; exact m2
  · rw [ht3]; exact m3
  · intro h; rw [ht1] at h; exact d01 (G.mul_left_cancel h)
  · intro h; rw [ht2] at h; exact d02 (G.mul_left_cancel h)
  · intro h; rw [ht3] at h; exact d03 (G.mul_left_cancel h)
  · intro h; rw [ht2, ht1] at h; exact d12 (G.mul_left_cancel h)
  · intro h; rw [ht3, ht1] at h; exact d13 (G.mul_left_cancel h)
  · intro h; rw [ht3, ht2] at h; exact d23 (G.mul_left_cancel h)

private theorem subsetCard_leftMul32 (G : FinGroup 32) (e : Fin 32) (S : Fin 32 → Bool) :
    subsetCard (fun x => S (G.mul e x)) = subsetCard S := by
  unfold subsetCard
  have hnd : ((List.finRange 32).map (G.mul e)).Nodup := by
    have rec_nd : ∀ l : List (Fin 32), l.Nodup → (l.map (G.mul e)).Nodup := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hnd'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd'.2⟩
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
        exact hnd'.1 (G.mul_left_cancel hab ▸ hb)
    exact rec_nd _ (List.nodup_finRange 32)
  have hperm : ((List.finRange 32).map (G.mul e)).Perm (List.finRange 32) := by
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 32)]
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _
      by_cases hm : x ∈ (List.finRange 32).map (G.mul e)
      · exact hm
      · exfalso
        have hndC : (x :: (List.finRange 32).map (G.mul e)).Nodup := List.nodup_cons.mpr ⟨hm, hnd⟩
        have hle := hndC.length_le_of_subset (fun z _ => List.mem_finRange z)
        simp at hle
  have hfl := (hperm.filter S).length_eq
  rw [List.filter_map, List.length_map] at hfl
  exact hfl

private theorem countTrueLits_neg_add_pos32 (α : Nat → Bool) (vs : List Nat) :
    countTrueLits α (vs.map negLit) + countTrueVars α vs = vs.length := by
  unfold countTrueLits countTrueVars
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, evalLit_negLit, List.length_cons]
    cases α v <;> simp <;> omega

/-- Kernel-checked LRAT upper bound `α_4(Q_8 × Z_4) ≤ 18`. -/
theorem upper_Q8xZ4_18 : Q8xZ4.UpperBound 18 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 18
  · exact hle
  · exfalso
    have hpos : 0 < ((List.finRange 32).filter S).length := by unfold subsetCard at hle; omega
    cases hf : (List.finRange 32).filter S with
    | nil => rw [hf] at hpos; simp at hpos
    | cons a0 _ =>
      have ha0 : S a0 = true := by
        have hm : a0 ∈ (List.finRange 32).filter S := by rw [hf]; exact List.mem_cons_self
        exact (List.mem_filter.mp hm).2
      let S' : Fin 32 → Bool := fun x => S (Q8xZ4.mul a0 x)
      have hfree' : Q8xZ4.AP4Free S' := leftMul32_ap4 Q8xZ4 a0 hfree
      have hcard' : subsetCard S' = subsetCard S := subsetCard_leftMul32 Q8xZ4 a0 S
      have hzero : S' ⟨0, by decide⟩ = true := by
        change S (Q8xZ4.mul a0 ⟨0, by decide⟩) = true
        have h1 : (⟨0, by decide⟩ : Fin 32) = Q8xZ4.one := by decide
        rw [h1, Q8xZ4.mul_one]; exact ha0
      let α : Nat → Bool := fun v => if h : v < 32 then S' ⟨v, h⟩ else false
      have hsplit : (if S' ⟨0, by decide⟩ then 1 else 0) + countTrueVars α free31Vars = subsetCard S' := by
        have hr : List.range 32 = 0 :: free31Vars := by decide
        have hr2 : List.range 32 = (List.finRange 32).map Fin.val := by decide
        have h1 : countTrueVars α (List.range 32) = subsetCard S' := by
          unfold countTrueVars subsetCard
          rw [hr2, List.filter_map, List.length_map]
          congr 1; apply List.filter_congr; intro x _; dsimp [α]; simp [x.isLt]
        rw [← h1, hr]
        unfold countTrueVars
        simp only [List.filter_cons, List.length_cons]
        have hα0 : α 0 = S' ⟨0, by decide⟩ := by dsimp [α]; simp
        rw [hα0]
        cases S' ⟨0, by decide⟩ <;> simp <;> omega
      have hleavesEq : ttreeLeaves free31Tree = free31Vars.map negLit := by decide
      have hlen31 : free31Vars.length = 31 := by decide
      have hnegSum := countTrueLits_neg_add_pos32 α free31Vars
      have hcap : countTrueLits α (ttreeLeaves free31Tree) ≤ 13 := by
        rw [hleavesEq]; rw [hzero] at hsplit; simp at hsplit; omega
      have hleavesLt : ∀ l ∈ ttreeLeaves free31Tree, litVar l < 32 := by
        have hall : ((ttreeLeaves free31Tree).all fun l => decide (litVar l < 32)) = true := by decide
        intro l hl; exact of_decide_eq_true (List.all_eq_true.mp hall l hl)
      obtain ⟨α', hagree, htot, _⟩ := totEncode_extend free31Tree 13 α true 32 hcap hleavesLt
      have hagree32 : ∀ i : Fin 32, α' i.val = S' i := fun i => by
        rw [hagree i.val (Or.inl i.isLt)]; dsimp [α]; simp [i.isLt]
      have hap : evalCNF α' (ap4Clauses32 Q8xZ4 q8z4_ap4Wits) = true :=
        evalCNF_ap4Clauses32 Q8xZ4 q8z4_ap4Wits hfree' hagree32
      have hu0 : evalCNF α' [[posLit 0]] = true := by
        simp [evalCNF, evalClause, evalLit_posLit, hagree32 ⟨0, by decide⟩, hzero]
      have hsat : evalCNF α' q8z4CNF = true := by
        unfold q8z4CNF
        rw [evalCNF_append, evalCNF_append, hap, hu0, htot]; rfl
      exact lrat_unsat_sound {nv} q8z4CNF lrat_q8z4 chk_q8z4 α' hsat

/-- **Exact kernel-checked equality `α_4(Q_8 × Z_4) = 18`!** -/
theorem exact_Q8xZ4 : Q8xZ4.ExactMax 18 :=
  ⟨lower_Q8xZ4_18, upper_Q8xZ4_18⟩

/-- **Exact kernel-checked equality `α_4(Q_8 × Z_4 × Z_2) = 36`!**
    Second independent non-abelian `|G'| = 2` exponent-4 order-64 group (quaternionic direct
    product, distinct from non-split `H_4^(2)`) attaining `36` with identical spectrum `(1,7,56,0)`
    and `448` unordered 4-APs as `Z_4^3` and `Twist2`! -/
theorem exact_Q8xZ4xZ2 : Q8xZ4xZ2.ExactMax 36 :=
  ⟨lower_Q8xZ4xZ2_36, by
    have h := z2_doubling Q8xZ4 18 upper_Q8xZ4_18
    simpa [Q8xZ4xZ2] using h⟩

end Staircase64Q8Z4Z2
'''
    out = ROOT / "lean" / "Staircase64Q8Z4Z2.lean"
    out.write_text(code, encoding="utf-8")
    print(f"Wrote {out} ({out.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
