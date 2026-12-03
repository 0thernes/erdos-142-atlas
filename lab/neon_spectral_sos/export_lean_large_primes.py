#!/usr/bin/env python3
"""
Export large-prime (p = 23, 29, 31, 37, 41) zero-float AGL(1, Z_p)-averaged Order-2 Lasserre
Sum-of-Squares certificates using zero-Array.getElem! List-streaming + QTree orbit lookup
(Lasserre2CyclicStream.lean) so pure Lean 4.35.0 kernel reduction (`rfl`, ZERO native_decide,
ZERO Classical.choice, ZERO axioms!) verifies even the 704x704 (p=37) and 862x862 (p=41)
Lasserre-2 relaxations!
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


def fmt_int_list(arr) -> str:
    return "[" + ", ".join(fmt_int(int(x)) for x in arr) + "]"


def fmt_nat_array(arr, per_line: int = 24) -> str:
    if len(arr) <= per_line:
        return "#[" + ", ".join(str(int(x)) for x in arr) + "]"
    chunks = []
    for i in range(0, len(arr), per_line):
        chunks.append("    " + ", ".join(str(int(x)) for x in arr[i : i + per_line]))
    return "#[\n" + ",\n".join(chunks) + "\n  ]"


def basis_pat(p: int, i: int):
    return [0] if i == 0 else [(p - i) % p, i % p]


def shift_res(p: int, s: int, U):
    return [(x + s) % p for x in U]


def find_3ap(p: int, L):
    s = set(L)
    for a in L:
        for b in L:
            if a != b:
                d = (b - a) % p
                c = (a + 2 * d) % p
                if c in s:
                    return (a, d)
    return None


def canon_wit(p: int, inv, U):
    L = sorted(set(x % p for x in U))
    ap = find_3ap(p, L)
    if ap is not None:
        return ("ap", ap[0], ap[1])
    if len(L) == 0:
        return ("orb", (), 1, 0)
    if len(L) == 1:
        x0 = L[0]
        return ("orb", (0,), 1, (p - x0) % p)
    if len(L) == 2:
        x0, x1 = L[0], L[1]
        a = inv[(x1 - x0) % p]
        s = (p - (a * x0) % p) % p
        return ("orb", (0, 1), a, s)
    best = None
    best_as = None
    for xi in L:
        for xj in L:
            if xi == xj:
                continue
            a = inv[(xj - xi) % p]
            s = (p - (a * xi) % p) % p
            img = tuple(sorted((a * x + s) % p for x in L))
            if best is None or img < best:
                best = img
                best_as = (a, s)
    return ("orb", best, best_as[0], best_as[1])


def pack_wit(p: int, w, orb_id_map, orb_reps):
    if w[0] == "ap":
        _, a, d = w
        return 2 * (a * p + d)
    else:
        _, rep, a, s = w
        if rep not in orb_id_map:
            orb_id_map[rep] = len(orb_reps)
            orb_reps.append(list(rep))
        oid = orb_id_map[rep]
        return 2 * ((oid * p + a) * p + s) + 1


def build_qtree_str(items, depth: int, indent: str = "  ") -> str:
    if depth == 0:
        r = items[0] if items else []
        return f"QTree.leaf [{', '.join(map(str, r))}]"
    if depth == 1:
        leaves = []
        for c in range(4):
            r = items[c] if c < len(items) else []
            leaves.append(f"QTree.leaf [{', '.join(map(str, r))}]")
        return "QTree.node (" + ") (".join(leaves) + ")"
    children = [build_qtree_str(items[c::4], depth - 1, indent + "  ") for c in range(4)]
    inner = f"\n{indent}  ".join(f"({ch})" for ch in children)
    return f"QTree.node\n{indent}  {inner}"


def emit_stream_module(c, w_list, mod_name: str, rec_depth: int = 500000, max_hb: int = 500000000):
    p = int(c["p"])
    M = (p - 1) // 2 + 1
    inv = inv_table(p)
    cv = [int(x) for x in c["c_vec"]]
    rc = [sum(cv[m] * cv[(m + t) % p] for m in range(p)) for t in range(p)]
    blk0 = [[int(x) for x in v] for v in c["blk0_vecs"]]
    blk1 = [[int(x) for x in v] for v in c["blk1_vecs"]]
    gram = lambda vecs, i, j: sum(v[i] * v[j] for v in vecs)
    c0 = gram(blk0, 0, 0)

    orb_reps = [[], [0], [0, 1]]
    orb_id_map = {(): 0, (0,): 1, (0, 1): 2}

    lin_list = []
    for i in range(M):
        coeff = 2 * p * gram(blk0, 0, 1 + i)
        U = basis_pat(p, i)
        code = pack_wit(p, canon_wit(p, inv, U), orb_id_map, orb_reps)
        lin_list.append((coeff, code))

    tri_rows = []
    for i in range(M):
        pi = basis_pat(p, i)
        row = []
        for j in range(M):
            pj = basis_pat(p, j)
            gv0 = gram(blk0, 1 + i, 1 + j) * p
            gv1 = gram(blk1, i, j)
            if gv0 == 0 and gv1 == 0:
                ws = []
            else:
                ws = [
                    pack_wit(p, canon_wit(p, inv, pi + shift_res(p, t, pj)), orb_id_map, orb_reps)
                    for t in range(p)
                ]
            row.append((gv0, gv1, ws))
        tri_rows.append(row)

    depth = 1
    while 4 ** depth < len(orb_reps):
        depth += 1
    padded = orb_reps + [[]] * (4 ** depth - len(orb_reps))
    orb_tree_str = build_qtree_str(padded, depth, indent="    ")

    l2_num = int(c["exact_ub_l2_num"])
    l2_den = int(c["exact_ub_l2_den"])
    cap_ub = int(c["floor_cap3_proved"])
    w_sz = len(w_list)

    use_rm = p >= 41
    imp_mod = "Lasserre2CyclicRowMerge" if use_rm else "Lasserre2CyclicStream"
    v_fn = "verifyCertBothRowMerge" if use_rm else "verifyCertBothStream"
    l2_thm = "agl_sos_bound_L2_rowMerge" if use_rm else "agl_sos_bound_L2_stream"
    cap_thm = "agl_sos_bound_cap3_rowMerge" if use_rm else "agl_sos_bound_cap3_stream"

    lines = [
        f"import NeonSpectralSos.{imp_mod}",
        "",
        "namespace NeonSpectralSos",
        "",
        f"set_option maxRecDepth {rec_depth}",
        f"set_option maxHeartbeats {max_hb}",
        "",
        f"def certP{p} : CyclicSosCert :=",
        f"  {{ p := {p}",
        f"    invTab := {fmt_nat_array(inv)}",
        f"    cVec := {fmt_int_array(cv)}",
        "    blk0 := [",
    ]
    for idx, v in enumerate(blk0):
        comma = "," if idx + 1 < len(blk0) else ""
        lines.append("      " + fmt_int_array(v) + comma)
    lines.append("    ]")
    lines.append("    blk1 := [")
    for idx, v in enumerate(blk1):
        comma = "," if idx + 1 < len(blk1) else ""
        lines.append("      " + fmt_int_array(v) + comma)
    lines.append("    ] }")
    lines.append("")
    lines.append(f"def orbTreeP{p} : QTree (List Nat) :=")
    lines.append(f"  {orb_tree_str}")
    lines.append("")
    lines.append(f"def triRowsP{p} : List (List (Int × Int × List Nat)) := [")
    for i, row in enumerate(tri_rows):
        row_comma = "," if i + 1 < len(tri_rows) else ""
        lines.append("  [")
        for j, (gv0, gv1, ws) in enumerate(row):
            ent_comma = "," if j + 1 < len(row) else ""
            ws_str = "[" + ", ".join(str(x) for x in ws) + "]"
            lines.append(f"    ({fmt_int(gv0)}, {fmt_int(gv1)}, {ws_str}){ent_comma}")
        lines.append(f"  ]{row_comma}")
    lines.append("]")
    lines.append("")
    lines.append(f"def streamCertP{p} : StreamSosCert :=")
    lines.append(f"  {{ cert := certP{p}")
    lines.append(f"    orbTree := orbTreeP{p}")
    lines.append(f"    rcList := {fmt_int_list(rc)}")
    lines.append(f"    c0 := {fmt_int(c0)}")
    lin_entries = ", ".join(f"({fmt_int(co)}, {cd})" for co, cd in lin_list)
    lines.append(f"    linList := [{lin_entries}]")
    lines.append(f"    triRows := triRowsP{p} }}")
    lines.append("")
    lines.append(f"def witnessP{p} : List Nat := {w_list}")
    lines.append("")
    lines.append(
        f"private theorem certP{p}_stream_ok : {v_fn} streamCertP{p} ({l2_num}) ({l2_den}) {cap_ub} = true := rfl"
    )
    lines.append("")
    lines.append(f"theorem lasserre2_cyclic_ub_p{p} {{D : Nat}} {{μ : List Nat → Int}}")
    lines.append(f"    (h : FeasibleL2Cyclic {p} D μ) :")
    lines.append(f"    ({l2_den} : Int) * sumObj {p} μ ≤ ({l2_num} : Int) * (D : Int) :=")
    lines.append(
        f"  {l2_thm} streamCertP{p} ({l2_num}) ({l2_den}) {cap_ub} certP{p}_stream_ok h"
    )
    lines.append("")
    lines.append(f"theorem cap3_cyclic_ub_p{p} {{S : Fin {p} → Bool}} (hfree : Cyclic3APFree {p} S) :")
    lines.append(f"    cyclicCard {p} S ≤ {cap_ub} :=")
    lines.append(
        f"  {cap_thm} streamCertP{p} ({l2_num}) ({l2_den}) {cap_ub} certP{p}_stream_ok hfree"
    )
    lines.append("")
    lines.append(f"theorem cap3_cyclic_lb_p{p} :")
    lines.append(f"    ∃ S : Fin {p} → Bool, Cyclic3APFree {p} S ∧ cyclicCard {p} S = {w_sz} :=")
    lines.append(f"  ⟨listToFinSet {p} witnessP{p}, cyclicWitness_sound (by decide)⟩")
    lines.append("")
    if w_sz == cap_ub:
        lines.append(
            f"/-- Exact tight determination `cap_3(ℤ_{p}) = {w_sz}` via pure algebraic Order-2 Lasserre SoS (zero search, zero axioms!). -/"
        )
        lines.append(f"theorem cap3_cyclic_exact_p{p} :")
        lines.append(f"    (∃ S : Fin {p} → Bool, Cyclic3APFree {p} S ∧ cyclicCard {p} S = {w_sz}) ∧")
        lines.append(f"    (∀ S : Fin {p} → Bool, Cyclic3APFree {p} S → cyclicCard {p} S ≤ {w_sz}) :=")
        lines.append(f"  ⟨cap3_cyclic_lb_p{p}, fun _ hfree => cap3_cyclic_ub_p{p} hfree⟩")
        lines.append("")

    lines.append("end NeonSpectralSos")
    out = LEAN_DIR / f"{mod_name}.lean"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out} (p={p}, orbs={len(orb_reps)}, qtree_depth={depth}, M={M})")


def main():
    certs = {c["p"]: c for c in json.loads(CERTS_PATH.read_text(encoding="utf-8"))}
    witnesses = json.loads(WIT_PATH.read_text(encoding="utf-8"))
    for p in [23, 29, 31, 37, 41]:
        emit_stream_module(certs[p], witnesses[str(p)], f"Lasserre2Certs{p}")


if __name__ == "__main__":
    main()
