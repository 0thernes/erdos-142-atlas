#!/usr/bin/env python3
"""
Export verified cyclic 3-AP-free witnesses and precomputed zero-float AGL(1, Z_p)-averaged
Order-2 Lasserre Sum-of-Squares certificates to pure Lean 4.35.0 modules using QTree
(zero Mathlib, zero Classical.choice, zero native_decide, zero axioms!).
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERTS_PATH = ROOT / "results" / "cyclic_l2_sos_certs.json"
WIT_PATH = ROOT / "results" / "cyclic_cap3_witnesses.json"
LEAN_DIR = ROOT / "lean" / "NeonSpectralSos"


def inv_table(p: int):
    return [0] + [pow(a, -1, p) for a in range(1, p)]


def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_int_array(arr) -> str:
    return "#[" + ", ".join(fmt_int(int(x)) for x in arr) + "]"


def fmt_nat_array(arr) -> str:
    return "#[" + ", ".join(str(int(x)) for x in arr) + "]"


def precomp_tables(c):
    p = int(c["p"])
    M = (p - 1) // 2 + 1
    cv = [int(x) for x in c["c_vec"]]
    rc = [sum(cv[m] * cv[(m + t) % p] for m in range(p)) for t in range(p)]
    blk0 = [[int(x) for x in v] for v in c["blk0_vecs"]]
    blk1 = [[int(x) for x in v] for v in c["blk1_vecs"]]
    gram = lambda vecs, i, j: sum(v[i] * v[j] for v in vecs)
    c0 = gram(blk0, 0, 0)
    lin0 = [2 * p * gram(blk0, 0, 1 + i) for i in range(M)]
    g0 = [gram(blk0, 1 + i, 1 + j) * p for i in range(M) for j in range(M)]
    g1 = [gram(blk1, i, j) for i in range(M) for j in range(M)]
    return rc, c0, lin0, g0, g1


def emit_tree_module(certs, witnesses, primes, mod_name: str, rec_depth: int = 16000, max_hb: int = 8000000):
    lines = [
        "import NeonSpectralSos.Lasserre2CyclicTree",
        "",
        "namespace NeonSpectralSos",
        "",
        f"set_option maxRecDepth {rec_depth}",
        f"set_option maxHeartbeats {max_hb}",
        "",
    ]
    by_p = {c["p"]: c for c in certs}
    for p in primes:
        c = by_p[p]
        w = witnesses[str(p)]
        inv_tab = inv_table(p)
        rc, c0, lin0, g0, g1 = precomp_tables(c)
        l2_num = int(c["exact_ub_l2_num"])
        l2_den = int(c["exact_ub_l2_den"])
        cap_ub = int(c["floor_cap3_proved"])
        w_sz = len(w)

        lines.append(f"def certP{p} : CyclicSosCert :=")
        lines.append("  { p := " + str(p))
        lines.append("    invTab := " + fmt_nat_array(inv_tab))
        lines.append("    cVec := " + fmt_int_array(c["c_vec"]))
        lines.append("    blk0 := [")
        for idx, v in enumerate(c["blk0_vecs"]):
            comma = "," if idx + 1 < len(c["blk0_vecs"]) else ""
            lines.append("      " + fmt_int_array(v) + comma)
        lines.append("    ]")
        lines.append("    blk1 := [")
        for idx, v in enumerate(c["blk1_vecs"]):
            comma = "," if idx + 1 < len(c["blk1_vecs"]) else ""
            lines.append("      " + fmt_int_array(v) + comma)
        lines.append("    ] }")
        lines.append("")
        lines.append(f"def precompP{p} : PrecompSosCert :=")
        lines.append(f"  {{ cert := certP{p}")
        lines.append("    rc := " + fmt_int_array(rc))
        lines.append("    c0 := " + fmt_int(c0))
        lines.append("    lin0 := " + fmt_int_array(lin0))
        lines.append("    g0 := " + fmt_int_array(g0))
        lines.append("    g1 := " + fmt_int_array(g1) + " }")
        lines.append("")
        lines.append(f"def witnessP{p} : List Nat := {w}")
        lines.append("")
        lines.append(
            f"private theorem certP{p}_tree_ok : verifyCertBothTree precompP{p} ({l2_num}) ({l2_den}) {cap_ub} = true := rfl"
        )
        lines.append("")
        lines.append(
            f"theorem lasserre2_cyclic_ub_p{p} {{D : Nat}} {{μ : List Nat → Int}}"
        )
        lines.append(f"    (h : FeasibleL2Cyclic {p} D μ) :")
        lines.append(
            f"    ({l2_den} : Int) * sumObj {p} μ ≤ ({l2_num} : Int) * (D : Int) :="
        )
        lines.append(
            f"  agl_sos_bound_L2_tree precompP{p} ({l2_num}) ({l2_den}) {cap_ub} certP{p}_tree_ok h"
        )
        lines.append("")
        lines.append(
            f"theorem cap3_cyclic_ub_p{p} {{S : Fin {p} → Bool}} (hfree : Cyclic3APFree {p} S) :"
        )
        lines.append(f"    cyclicCard {p} S ≤ {cap_ub} :=")
        lines.append(
            f"  agl_sos_bound_cap3_tree precompP{p} ({l2_num}) ({l2_den}) {cap_ub} certP{p}_tree_ok hfree"
        )
        lines.append("")
        lines.append(f"theorem cap3_cyclic_lb_p{p} :")
        lines.append(
            f"    ∃ S : Fin {p} → Bool, Cyclic3APFree {p} S ∧ cyclicCard {p} S = {w_sz} :="
        )
        lines.append(
            f"  ⟨listToFinSet {p} witnessP{p}, cyclicWitness_sound (by decide)⟩"
        )
        lines.append("")
        if w_sz == cap_ub:
            lines.append(
                f"/-- Exact tight determination `cap_3(ℤ_{p}) = {w_sz}` via pure algebraic Order-2 Lasserre SoS (zero search, zero axioms!). -/"
            )
            lines.append(f"theorem cap3_cyclic_exact_p{p} :")
            lines.append(
                f"    (∃ S : Fin {p} → Bool, Cyclic3APFree {p} S ∧ cyclicCard {p} S = {w_sz}) ∧"
            )
            lines.append(
                f"    (∀ S : Fin {p} → Bool, Cyclic3APFree {p} S → cyclicCard {p} S ≤ {w_sz}) :="
            )
            lines.append(f"  ⟨cap3_cyclic_lb_p{p}, fun _ hfree => cap3_cyclic_ub_p{p} hfree⟩")
            lines.append("")

    lines.append("end NeonSpectralSos")
    out = LEAN_DIR / f"{mod_name}.lean"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out} ({len(primes)} primes: {primes})")


def main():
    certs = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    witnesses = json.loads(WIT_PATH.read_text(encoding="utf-8"))
    emit_tree_module(certs, witnesses, [5, 7, 11, 13], "Lasserre2CertsA", rec_depth=16000, max_hb=8000000)
    emit_tree_module(certs, witnesses, [17, 19], "Lasserre2CertsB", rec_depth=32000, max_hb=20000000)
    emit_tree_module(certs, witnesses, [23], "Lasserre2Certs23", rec_depth=32000, max_hb=40000000)
    emit_tree_module(certs, witnesses, [29], "Lasserre2Certs29", rec_depth=64000, max_hb=80000000)
    emit_tree_module(certs, witnesses, [31], "Lasserre2Certs31", rec_depth=64000, max_hb=80000000)
    emit_tree_module(certs, witnesses, [37], "Lasserre2Certs37", rec_depth=64000, max_hb=160000000)
    emit_tree_module(certs, witnesses, [41], "Lasserre2Certs41", rec_depth=64000, max_hb=160000000)


if __name__ == "__main__":
    main()
