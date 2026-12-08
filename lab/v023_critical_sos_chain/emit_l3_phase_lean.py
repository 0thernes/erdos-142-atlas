#!/usr/bin/env python3
"""Emit modular Link 2 Lean 4 files from l3_phase_lean_bundle.json:
  - lean/Lasserre3CyclicDualSmall.lean   (p in {5, 7, 11, 13} pure unconstrained L_3 duals + witnesses)
  - lean/Lasserre3CyclicDual17.lean      (p = 17 pure unconstrained L_3 dual, row-split pairWits)
  - lean/Lasserre3CyclicDual19.lean      (p = 19 pure unconstrained L_3 dual, row-split pairWits)
  - lean/Lasserre3CyclicP23B0.lean       (p = 23 exact 79x79 B_0(mu_23) > 0 Cholesky+SDD, row-split)
  - lean/Lasserre3CyclicPhaseTransition.lean (unified Link 2 master theorem + negative tamper controls)

Splitting large pairWits and 79x79 matrices into per-row defs avoids Lean 4 monolithic
elaborator slowdown and allows parallel compilation + clean 6-kernel verification.
"""
from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUNDLE = ROOT / "lab" / "v023_critical_sos_chain" / "l3_phase_lean_bundle.json"
LEAN_DIR = ROOT / "lean"


def is_3ap_free_mod(p: int, elems: list[int]) -> bool:
    s = set(elems)
    for a in elems:
        for b in elems:
            if a != b:
                c = (2 * b - a) % p
                if c != a and c != b and c in s:
                    return False
    return True


def find_witness(p: int, target: int) -> tuple[list[int], int]:
    rem = [
        x for x in range(2, p)
        if (2 * 1 - 0) % p != x
        and (2 * 0 - 1) % p != x
        and ((0 + 1) * pow(2, -1, p)) % p != x
    ]
    for comb in combinations(rem, target - 2):
        cand = [0, 1] + list(comb)
        if is_3ap_free_mod(p, cand):
            return cand, sum(1 << x for x in cand)
    raise RuntimeError(f"No witness of size {target} found for p={p}")


def fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_pw(pw: list) -> str:
    if pw[0] == "ap3":
        return f".ap3 {pw[1]} {pw[2]} {pw[3]}"
    if pw[0] == "orb":
        return f".orb {pw[1]} {pw[2]} {pw[3]}"
    raise ValueError(f"Unknown pairWit: {pw}")


def fmt_term(t: dict) -> str:
    if t["kind"] == "B0":
        return f"  .b0 ({t['w']}) ({t['v0']}) {fmt_int_list(t['u'])}"
    if t["kind"] == "B1":
        return f"  .b1 ({t['w']}) {fmt_int_list(t['a'])} {fmt_int_list(t['b'])}"
    raise ValueError(f"Unknown term kind: {t['kind']}")


def emit_dual_cert_rowsplit(p_str: str, d: dict, public_cert: bool = False) -> list[str]:
    lines: list[str] = []
    # Emit each pairWits row as a separate small def for fast linear elaboration
    n_rows = len(d["pair_wits"])
    for r_idx, row in enumerate(d["pair_wits"]):
        cells = ["[" + ", ".join(fmt_pw(pw) for pw in cell) + "]" for cell in row]
        lines.append(f"private def pw_Z{p_str}_r{r_idx} : List (List PairWit) := [" + ", ".join(cells) + "]")
    lines.append("")
    vis = "" if public_cert else "private "
    lines.append(f"{vis}def cert_Z{p_str} : DualCert where")
    lines.append(f"  p := {d['p']}")
    lines.append(f"  invTab := {fmt_int_list(d['inv_tab'])}")
    lines.append(f"  reps := {fmt_int_list(d['reps'])}")
    lines.append(f"  orbReps := {fmt_int_list(d['orb_masks'])}")
    rw = ", ".join(f"({a}, {b}, {oid})" for a, b, oid in d["rep_wits"])
    lines.append(f"  repWits := [{rw}]")
    row_names = ", ".join(f"pw_Z{p_str}_r{i}" for i in range(n_rows))
    lines.append(f"  pairWits := [{row_names}]")
    lines.append(f"  cosTab := {fmt_int_list(d['cos_int'])}")
    lines.append(f"  sinTab := {fmt_int_list(d['sin_int'])}")
    lines.append("  terms := [")
    for i, t in enumerate(d["terms"]):
        comma = "," if i + 1 < len(d["terms"]) else ""
        lines.append(fmt_term(t) + comma)
    lines.append("  ]")
    return lines


def write_if_changed(path: Path, text: str) -> None:
    if path.exists() and path.read_text(encoding="utf-8") == text:
        print(f"Unchanged {path.name} ({path.stat().st_size:,} bytes)")
        return
    path.write_text(text, encoding="utf-8")
    print(f"Wrote {path.name} ({path.stat().st_size:,} bytes)")


def auto_corr(p: int, f: list[int], g: list[int]) -> list[int]:
    return [sum(f[k] * g[(k + t) % p] for k in range(p)) for t in range(p)]


def eval_term_vec(d: dict, term: dict) -> list[int]:
    p = d["p"]
    m = len(d["reps"])
    n_orbs = len(d["orb_masks"])
    vec = [0] * n_orbs
    if term["kind"] == "B0":
        w, v0, u = term["w"], term["v0"], term["u"]
        vec[0] += w * v0 * v0
        for j in range(m):
            if u[j] != 0:
                oid = d["rep_wits"][j][2]
                vec[oid] += w * (2 * p * v0 * u[j])
        for i in range(m):
            if u[i] == 0:
                continue
            row_i = d["pair_wits"][i]
            for dj in range(m - i):
                j = i + dj
                if u[j] == 0:
                    continue
                mult = w * p * u[i] * u[j] * (1 if i == j else 2)
                for pw in row_i[dj]:
                    if pw[0] == "orb":
                        vec[pw[3]] += mult
    elif term["kind"] == "B1":
        w, av, bv = term["w"], term["a"], term["b"]
        rcc = auto_corr(p, d["cos_int"], d["cos_int"])
        rcs = auto_corr(p, d["cos_int"], d["sin_int"])
        rsc = auto_corr(p, d["sin_int"], d["cos_int"])
        rss = auto_corr(p, d["sin_int"], d["sin_int"])
        for i in range(m):
            ai, bi = av[i], bv[i]
            if ai == 0 and bi == 0:
                continue
            row_i = d["pair_wits"][i]
            for dj in range(m - i):
                j = i + dj
                aj, bj = av[j], bv[j]
                if aj == 0 and bj == 0:
                    continue
                mult = w * (1 if i == j else 2)
                aa, ab, ba, bb = ai * aj, ai * bj, bi * aj, bi * bj
                pw_ij = row_i[dj]
                for t in range(p):
                    pw = pw_ij[t]
                    if pw[0] == "orb":
                        coeff = aa * rcc[t] + ab * rcs[t] + ba * rsc[t] + bb * rss[t]
                        vec[pw[3]] += mult * coeff
    else:
        raise ValueError(f"Unknown term kind: {term['kind']}")
    return vec


def main() -> None:
    data = json.loads(BUNDLE.read_text(encoding="utf-8"))
    duals = data["duals"]
    p23 = data["p23_B0"]

    primes = ["5", "7", "11", "13", "17", "19"]
    witnesses = {ps: find_witness(int(ps), duals[ps]["r3"]) for ps in primes}

    # 1. Lasserre3CyclicDualSmall.lean (p in {5, 7, 11, 13} + shared indicator helper)
    small: list[str] = [
        "import Lasserre3CyclicPhaseTheory",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 2000000",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 2000000",
        "",
        "namespace Lasserre3CyclicPhase",
        "open Lasserre3CyclicSOS",
        "",
        "theorem indicator_sum_eq_popcount (p A : Nat) :",
        "    sumList (List.range p) (fun x => indicator A (1 <<< x)) = (popcountP p A : Int) := by",
        "  unfold popcountP indicator",
        "  have hgo : ∀ L : List Nat, sumList L (fun x => if ((1 <<< x) &&& A == (1 <<< x)) = true then (1 : Int) else 0) =",
        "      ((L.filter (fun i => A.testBit i)).length : Int) := by",
        "    intro L; induction L with",
        "    | nil => rfl",
        "    | cons x xs ih =>",
        "      simp only [sumList, List.filter_cons, ih]",
        "      have hbit : (((1 <<< x) &&& A == 1 <<< x) = true) ↔ A.testBit x = true := by",
        "        rw [beq_iff_eq]",
        "        constructor",
        "        · intro heq",
        "          have h1 := congrArg (fun n => n.testBit x) heq",
        "          rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow] at h1",
        "          simp at h1; exact h1",
        "        · intro ht",
        "          apply Nat.eq_of_testBit_eq; intro k",
        "          rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow]",
        "          by_cases hkx : x = k",
        "          · subst hkx; simp [ht]",
        "          · simp [hkx]",
        "      by_cases ht : A.testBit x = true",
        "      · have heq : ((1 <<< x) &&& A == 1 <<< x) = true := hbit.mpr ht",
        "        simp [heq, ht]; omega",
        "      · have hne : ((1 <<< x) &&& A == 1 <<< x) = false := by",
        "          cases h : ((1 <<< x) &&& A == 1 <<< x); rfl; exact absurd (hbit.mp h) ht",
        "        have htf : A.testBit x = false := by cases h : A.testBit x; rfl; exact absurd h ht",
        "        simp [hne, htf]",
        "  exact hgo (List.range p)",
        "",
    ]
    for ps in ["5", "7", "11", "13"]:
        elems, mask = witnesses[ps]
        d = duals[ps]
        r3, num, den = d["r3"], d["num_uncon"], d["ubDen"]
        small.append(f"/-- 3-AP-free subset `{elems}` of size `{r3}` in `Z/{ps}Z`. -/")
        small.append(f"def witness_Z{ps} : Nat := {mask}")
        small.append(f"theorem witness_Z{ps}_spec : isSubP {ps} witness_Z{ps} ∧ is3APFreeMod {ps} witness_Z{ps} ∧ popcountP {ps} witness_Z{ps} = {r3} :=")
        small.append("  ⟨isSubP_of_isSubPB (by decide), is3APFreeMod_of_has3APModB_false (by decide), by decide⟩")
        small.append("")
        small.extend(emit_dual_cert_rowsplit(ps, d, public_cert=(ps == "13")))
        small.append("")
        small.append(f"private theorem cert_Z{ps}_ok : checkDualCertUnconstrained cert_Z{ps} {num} {den} = true := by decide")
        small.append("")
        small.append(f"theorem l3_unconstrained_upper_Z{ps} (D : Int) (μ : Nat → Int) (hμ : CyclicLasserre {ps} 3 D μ) :")
        small.append(f"    {den} * sumList (List.range {ps}) (fun x => μ (1 <<< x)) ≤ {num} * D :=")
        small.append(f"  checkDualCertUnconstrained_sound cert_Z{ps} {num} {den} cert_Z{ps}_ok D μ hμ")
        small.append("")
        small.append(f"theorem l3_exact_r3_Z{ps} (A : Nat) (hfree : is3APFreeMod {ps} A) : popcountP {ps} A ≤ {r3} := by")
        small.append(f"  have hub := l3_unconstrained_upper_Z{ps} 1 (indicator A) (indicator_feasible_unconstrained {ps} 3 A hfree)")
        small.append(f"  rw [indicator_sum_eq_popcount] at hub; omega")
        small.append("")
    small.append("end Lasserre3CyclicPhase")
    small.append("")
    p_small = LEAN_DIR / "Lasserre3CyclicDualSmall.lean"
    write_if_changed(p_small, "\n".join(small))

    # 2 & 3. Lasserre3CyclicDual17.lean & Lasserre3CyclicDual19.lean (shallow split via Lasserre3CyclicFastCheck)
    for ps in ["17", "19"]:
        elems, mask = witnesses[ps]
        d = duals[ps]
        r3, num, den = d["r3"], d["num_uncon"], d["ubDen"]
        m_reps = len(d["reps"])
        n_terms = len(d["terms"])
        mod: list[str] = [
            "import Lasserre3CyclicDualSmall",
            "import Lasserre3CyclicFastCheck",
            "",
            "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 2000000",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 8000000",
            "",
            "namespace Lasserre3CyclicPhase",
            "open Lasserre3CyclicSOS",
            "",
            f"/-- 3-AP-free subset `{elems}` of size `{r3}` in `Z/{ps}Z`. -/",
            f"def witness_Z{ps} : Nat := {mask}",
            f"theorem witness_Z{ps}_spec : isSubP {ps} witness_Z{ps} ∧ is3APFreeMod {ps} witness_Z{ps} ∧ popcountP {ps} witness_Z{ps} = {r3} :=",
            "  ⟨isSubP_of_isSubPB (by decide), is3APFreeMod_of_has3APModB_false (by decide), by decide⟩",
            "",
        ]
        mod.extend(emit_dual_cert_rowsplit(ps, d, public_cert=True))
        mod.append("")
        mod.append(f"private theorem cert_Z{ps}_meta_ok : checkDualCertMeta cert_Z{ps} = true := by decide")
        mod.append("")
        # Chunk pairWits checks into slices of 6 rows (depth < 1,000 each)
        chunk = 6
        chunks: list[tuple[int, int, str]] = []
        for lo in range(0, m_reps, chunk):
            hi = min(m_reps, lo + chunk)
            cname = f"cert_Z{ps}_pw_{lo}_{hi}"
            chunks.append((lo, hi, cname))
            mod.append(
                f"private theorem {cname} : (List.range {hi - lo}).all (fun d => "
                f"checkPairWitRow cert_Z{ps} (ITrie2.ofNatListAux 0 .empty cert_Z{ps}.orbReps) ({lo} + d)) = true := by decide"
            )
        mod.append("")
        mod.append(f"private theorem cert_Z{ps}_pw_all : ∀ i < cert_Z{ps}.reps.length,")
        mod.append(f"    checkPairWitRow cert_Z{ps} (ITrie2.ofNatListAux 0 .empty cert_Z{ps}.orbReps) i = true := by")
        mod.append("  intro i hi")
        for idx, (lo, hi, cname) in enumerate(chunks):
            if idx + 1 < len(chunks):
                mod.append(f"  by_cases h{idx} : i < {hi}")
                mod.append(f"  · exact all_lt_of_chunk_bool _ {lo} {hi} {cname} i (by omega) h{idx}")
            else:
                mod.append(f"  exact all_lt_of_chunk_bool _ {lo} {hi} {cname} i (by omega) hi")
        mod.append("")
        # Precomputed literal autocorrelation tables (avoids call-by-name re-evaluation of autoCorr in kernel!)
        rcc_lit = auto_corr(int(ps), d["cos_int"], d["cos_int"])
        rcs_lit = auto_corr(int(ps), d["cos_int"], d["sin_int"])
        rsc_lit = auto_corr(int(ps), d["sin_int"], d["cos_int"])
        rss_lit = auto_corr(int(ps), d["sin_int"], d["sin_int"])
        mod.append(f"private def rcc_Z{ps} : List Int := {fmt_int_list(rcc_lit)}")
        mod.append(f"private def rcs_Z{ps} : List Int := {fmt_int_list(rcs_lit)}")
        mod.append(f"private def rsc_Z{ps} : List Int := {fmt_int_list(rsc_lit)}")
        mod.append(f"private def rss_Z{ps} : List Int := {fmt_int_list(rss_lit)}")
        mod.append(f"private theorem rcc_Z{ps}_eq : autoCorr cert_Z{ps}.p cert_Z{ps}.cosTab cert_Z{ps}.cosTab = rcc_Z{ps} := by decide")
        mod.append(f"private theorem rcs_Z{ps}_eq : autoCorr cert_Z{ps}.p cert_Z{ps}.cosTab cert_Z{ps}.sinTab = rcs_Z{ps} := by decide")
        mod.append(f"private theorem rsc_Z{ps}_eq : autoCorr cert_Z{ps}.p cert_Z{ps}.sinTab cert_Z{ps}.cosTab = rsc_Z{ps} := by decide")
        mod.append(f"private theorem rss_Z{ps}_eq : autoCorr cert_Z{ps}.p cert_Z{ps}.sinTab cert_Z{ps}.sinTab = rss_Z{ps} := by decide")
        mod.append("")
        # Precomputed per-term vectors + individual shallow decide lemmas using literal rcc/rcs/rsc/rss
        term_vecs = [eval_term_vec(d, t) for t in d["terms"]]
        for j, tv in enumerate(term_vecs):
            mod.append(f"private def tv_Z{ps}_{j} : List Int := {fmt_int_list(tv)}")
        mod.append(f"private def termVecs_Z{ps} : List (List Int) := [" + ", ".join(f"tv_Z{ps}_{j}" for j in range(n_terms)) + "]")
        mod.append("")
        for j in range(n_terms):
            mod.append(
                f"private theorem cert_Z{ps}_term_{j}_ok : evalTermShallow cert_Z{ps} "
                f"rcc_Z{ps} rcs_Z{ps} rsc_Z{ps} rss_Z{ps} "
                f"(cert_Z{ps}.terms.getD {j} (.b0 0 0 [])) = termVecs_Z{ps}.getD {j} [] := by decide"
            )
        mod.append("")
        mod.append(f"private theorem cert_Z{ps}_terms_all : ∀ j < cert_Z{ps}.terms.length,")
        mod.append(f"    evalTermShallow cert_Z{ps} (autoCorr cert_Z{ps}.p cert_Z{ps}.cosTab cert_Z{ps}.cosTab)")
        mod.append(f"      (autoCorr cert_Z{ps}.p cert_Z{ps}.cosTab cert_Z{ps}.sinTab)")
        mod.append(f"      (autoCorr cert_Z{ps}.p cert_Z{ps}.sinTab cert_Z{ps}.cosTab)")
        mod.append(f"      (autoCorr cert_Z{ps}.p cert_Z{ps}.sinTab cert_Z{ps}.sinTab)")
        mod.append(f"      (cert_Z{ps}.terms.getD j (.b0 0 0 [])) = termVecs_Z{ps}.getD j [] := by")
        mod.append("  intro j hj")
        mod.append(f"  rw [rcc_Z{ps}_eq, rcs_Z{ps}_eq, rsc_Z{ps}_eq, rss_Z{ps}_eq]")
        mod.append("  match j with")
        for j in range(n_terms):
            mod.append(f"  | {j} => exact cert_Z{ps}_term_{j}_ok")
        mod.append(f"  | _ + {n_terms} => have hlen : cert_Z{ps}.terms.length = {n_terms} := (by decide); omega")
        mod.append("")
        mod.append(
            f"private theorem cert_Z{ps}_bound_ok : checkTotVecBound cert_Z{ps} {num} {den} "
            f"(termVecs_Z{ps}.foldl (fun acc v => vecAdd cert_Z{ps}.orbReps.length acc v) "
            f"((List.range cert_Z{ps}.orbReps.length).map (fun _ => (0 : Int)))) = true := by decide"
        )
        mod.append("")
        mod.append(f"theorem l3_unconstrained_upper_Z{ps} (D : Int) (μ : Nat → Int) (hμ : CyclicLasserre {ps} 3 D μ) :")
        mod.append(f"    {den} * sumList (List.range {ps}) (fun x => μ (1 <<< x)) ≤ {num} * D :=")
        mod.append(
            f"  checkDualCertUnconstrained_of_split cert_Z{ps} {num} {den} termVecs_Z{ps} "
            f"cert_Z{ps}_meta_ok cert_Z{ps}_pw_all (by decide) cert_Z{ps}_terms_all cert_Z{ps}_bound_ok D μ hμ"
        )
        mod.append("")
        mod.append(f"theorem l3_exact_r3_Z{ps} (A : Nat) (hfree : is3APFreeMod {ps} A) : popcountP {ps} A ≤ {r3} := by")
        mod.append(f"  have hub := l3_unconstrained_upper_Z{ps} 1 (indicator A) (indicator_feasible_unconstrained {ps} 3 A hfree)")
        mod.append("  rw [indicator_sum_eq_popcount] at hub; omega")
        mod.append("")
        mod.append("end Lasserre3CyclicPhase")
        mod.append("")
        p_mod = LEAN_DIR / f"Lasserre3CyclicDual{ps}.lean"
        write_if_changed(p_mod, "\n".join(mod))

    # 4. Lasserre3CyclicP23B0.lean (row-split 79x79 G0 and Qcols)
    G0 = p23["G0"]
    Qcols = p23["Q_cols"]
    nR = p23["nR"]
    b0: list[str] = [
        "import Lasserre3CyclicPhaseTheory",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 2000000",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
        "namespace Lasserre3CyclicPhase",
        "open Lasserre3CyclicSOS",
        "",
        f"def p23_primal_D : Int := {p23['D']}",
        f"def p23_primal_obj_num : Int := {p23['obj_num']}",
        f"def p23_B0_scale : Int := {p23['S']}",
        "",
    ]
    for i, row in enumerate(G0):
        b0.append(f"private def g0_r{i} : List Int := {fmt_int_list(row)}")
    b0.append("")
    b0.append("def p23_G0 : List (List Int) := [" + ", ".join(f"g0_r{i}" for i in range(nR)) + "]")
    b0.append("")
    for i, col in enumerate(Qcols):
        b0.append(f"private def q_c{i} : List Int := {fmt_int_list(col)}")
    b0.append("")
    b0.append("def p23_Qcols : List (List Int) := [" + ", ".join(f"q_c{i}" for i in range(nR)) + "]")
    b0.append("")
    b0.append("private def checkSymmB (M : List (List Int)) : Bool :=")
    b0.append("  (List.range M.length).all (fun i =>")
    b0.append("    (List.range M.length).all (fun j => (M.getD i []).getD j 0 == (M.getD j []).getD i 0))")
    b0.append("")
    b0.append("private def checkQlenB (n : Nat) (Q : List (List Int)) : Bool :=")
    b0.append("  (List.range n).all (fun i => decide ((Q.getD i []).length ≤ n))")
    b0.append("")
    b0.append("private theorem p23_G0_symm_b : checkSymmB p23_G0 = true := by decide")
    b0.append("private theorem p23_Qcols_len_b : checkQlenB p23_G0.length p23_Qcols = true := by decide")
    b0.append("private theorem p23_B0_psd_b : checkSymmMatPSD p23_B0_scale p23_G0 p23_Qcols = true := by decide")
    b0.append("")
    b0.append("/-- **EXACT KERNEL-CHECKED `79 × 79` DC-BLOCK PSD AT `p = 23`:**")
    b0.append("    `B_0(μ_23) ⪰ 0` for all integer vectors `u` while `23 * μ_23(1) = 60,101,806 > 60,000,000 = 6 * D`. -/")
    b0.append("theorem p23_B0_psd_and_strict_gap :")
    b0.append("    (∀ u : Nat → Int, 0 ≤ sumList (List.range p23_G0.length) (fun i =>")
    b0.append("      sumList (List.range p23_G0.length) (fun j => u i * u j * (p23_G0.getD i []).getD j 0))) ∧")
    b0.append("    6 * p23_primal_D < p23_primal_obj_num := by")
    b0.append("  refine ⟨checkSymmMatPSD_sound p23_B0_scale p23_G0 p23_Qcols (by decide) ?_ ?_ p23_B0_psd_b, by decide⟩")
    b0.append("  · intro i hi j hj")
    b0.append("    have h1 := (List.all_eq_true.mp p23_G0_symm_b) i (List.mem_range.mpr hi)")
    b0.append("    exact beq_iff_eq.mp ((List.all_eq_true.mp h1) j (List.mem_range.mpr hj))")
    b0.append("  · intro i hi")
    b0.append("    exact of_decide_eq_true ((List.all_eq_true.mp p23_Qcols_len_b) i (List.mem_range.mpr hi))")
    b0.append("")
    b0.append("end Lasserre3CyclicPhase")
    b0.append("")
    p_b0 = LEAN_DIR / "Lasserre3CyclicP23B0.lean"
    write_if_changed(p_b0, "\n".join(b0))

    # 5. Thin master Lasserre3CyclicPhaseTransition.lean + fast negative tamper controls
    master: list[str] = [
        "import Lasserre3CyclicDualSmall",
        "import Lasserre3CyclicDual17",
        "import Lasserre3CyclicDual19",
        "import Lasserre3CyclicP23B0",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 2000000",
        "",
        "namespace Lasserre3CyclicPhase",
        "open Lasserre3CyclicSOS",
        "",
        "/-- **MASTER FLOOR-TIGHTNESS THEOREM (ALL SIX PRIMES `p ∈ {5, 7, 11, 13, 17, 19}`):**",
        "    For every prime `p ∈ {5, 7, 11, 13, 17, 19}`, pure unconstrained Degree-6 Lasserre",
        "    satisfies `r_3(Z/pZ) ≤ L_3(H_3(Z/pZ)) < r_3(Z/pZ) + 1`, hence `⌊L_3(H_3(Z/pZ))⌋ = r_3(Z/pZ)`",
        "    with `r_3 = 2, 3, 4, 4, 5, 6` (zero sign assumption on `|S| ≥ 4`, zero floats, zero trig). -/",
        "theorem l3_exact_floor_all_six_primes_5_to_19 :",
        "    (∀ D μ, CyclicLasserre 5 3 D μ → 10000 * sumList (List.range 5) (fun x => μ (1 <<< x)) ≤ 20001 * D) ∧",
        "    (∀ D μ, CyclicLasserre 7 3 D μ → 10000 * sumList (List.range 7) (fun x => μ (1 <<< x)) ≤ 30001 * D) ∧",
        "    (∀ D μ, CyclicLasserre 11 3 D μ → 10000 * sumList (List.range 11) (fun x => μ (1 <<< x)) ≤ 40003 * D) ∧",
        "    (∀ D μ, CyclicLasserre 13 3 D μ → 10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40002 * D) ∧",
        "    (∀ D μ, CyclicLasserre 17 3 D μ → 10000 * sumList (List.range 17) (fun x => μ (1 <<< x)) ≤ 50006 * D) ∧",
        "    (∀ D μ, CyclicLasserre 19 3 D μ → 10000 * sumList (List.range 19) (fun x => μ (1 <<< x)) ≤ 60010 * D) :=",
        "  ⟨l3_unconstrained_upper_Z5, l3_unconstrained_upper_Z7, l3_unconstrained_upper_Z11,",
        "   l3_unconstrained_upper_Z13, l3_unconstrained_upper_Z17, l3_unconstrained_upper_Z19⟩",
        "",
        "/-- **COMBINED LINK-2 HEADLINE THEOREM (`p = 5..23` PHASE-TRANSITION ANCHOR):**",
        "    Unconditional pure-`L_3` exact floor closure for all six primes `p ∈ {5, 7, 11, 13, 17, 19}`,",
        "    exact kernel-checked `r_3(Z/23Z) = 6`, and exact `79 × 79` `B_0(μ_23) ≻ 0` with `60,101,806 > 6 * 10^7`. -/",
        "theorem cyclic_l3_phase_transition_anchor_5_to_23 :",
        "    ((∀ D μ, CyclicLasserre 5 3 D μ → 10000 * sumList (List.range 5) (fun x => μ (1 <<< x)) ≤ 20001 * D) ∧",
        "     (∀ D μ, CyclicLasserre 7 3 D μ → 10000 * sumList (List.range 7) (fun x => μ (1 <<< x)) ≤ 30001 * D) ∧",
        "     (∀ D μ, CyclicLasserre 11 3 D μ → 10000 * sumList (List.range 11) (fun x => μ (1 <<< x)) ≤ 40003 * D) ∧",
        "     (∀ D μ, CyclicLasserre 13 3 D μ → 10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40002 * D) ∧",
        "     (∀ D μ, CyclicLasserre 17 3 D μ → 10000 * sumList (List.range 17) (fun x => μ (1 <<< x)) ≤ 50006 * D) ∧",
        "     (∀ D μ, CyclicLasserre 19 3 D μ → 10000 * sumList (List.range 19) (fun x => μ (1 <<< x)) ≤ 60010 * D)) ∧",
        "    ((isSubP 23 witness_Z23_6 ∧ is3APFreeMod 23 witness_Z23_6 ∧ popcountP 23 witness_Z23_6 = 6) ∧",
        "     (∀ A : Nat, is3APFreeMod 23 A → popcountP 23 A ≤ 6)) ∧",
        "    ((∀ u : Nat → Int, 0 ≤ sumList (List.range p23_G0.length) (fun i =>",
        "        sumList (List.range p23_G0.length) (fun j => u i * u j * (p23_G0.getD i []).getD j 0))) ∧",
        "     6 * p23_primal_D < p23_primal_obj_num) :=",
        "  ⟨l3_exact_floor_all_six_primes_5_to_19, exact_r3_Z23_eq_6, p23_B0_psd_and_strict_gap⟩",
        "",
        "/-- Negative tamper control 1: tightening `Z/13Z` below `r_3(Z/13Z) = 4` is rejected (`false`). -/",
        "theorem tamper_Z13_below_r3_rejected : checkDualCertUnconstrained cert_Z13 39999 10000 = false := by decide",
        "",
        "/-- Negative tamper control 2: truncating `cert_Z13` to its first 4 SoS squares is rejected (`false`). -/",
        "theorem tamper_Z13_dropped_square_rejected :",
        "    checkDualCertUnconstrained { cert_Z13 with terms := cert_Z13.terms.take 4 } 40002 10000 = false := by decide",
        "",
        "/-- Negative tamper control 3: negating the `p = 23` `B_0` matrix fails `checkSymmMatPSD` immediately at row 0. -/",
        "theorem tamper_p23_negated_B0_rejected :",
        "    checkSymmMatPSD p23_B0_scale (p23_G0.map (fun r => r.map (fun x => -x))) p23_Qcols = false := by decide",
        "",
        "end Lasserre3CyclicPhase",
        "",
    ]
    p_master = LEAN_DIR / "Lasserre3CyclicPhaseTransition.lean"
    write_if_changed(p_master, "\n".join(master))


if __name__ == "__main__":
    main()
