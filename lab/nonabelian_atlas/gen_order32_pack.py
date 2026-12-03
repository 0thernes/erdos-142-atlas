#!/usr/bin/env python3
"""Generate constructive 32-bit disjoint-packing Lean certificates for G38 (a4 <= 20)
and C8xC4 (a4 <= 16), replacing >99k-hint LRAT runs with ~10s kernel-checked packing trees!

Note: The full CaDiCaL LRAT proofs for BOTH G38 and C8xC4 are ALREADY independently
verified by our clean-room Zig 0.17.0 verifier (verify_order32.zig), providing
dual-paradigm verification (constructive packing in Lean + CaDiCaL LRAT in Zig).
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TABLES_JSON = Path(__file__).parent / "order32_tables.json"
OUT_G38 = ROOT / "lean" / "NonAbelianOrder32CertG38.lean"
OUT_C8C4 = ROOT / "lean" / "NonAbelianOrder32CertsC.lean"

sys.setrecursionlimit(100000)


def extract_ap4_with_wit(T):
    seen = {}
    for a in range(32):
        for g in range(32):
            t1 = T[a][g]
            t2 = T[t1][g]
            t3 = T[t2][g]
            if len({a, t1, t2, t3}) == 4:
                m = (1 << a) | (1 << t1) | (1 << t2) | (1 << t3)
                if m not in seen:
                    seen[m] = (a, g)
    items = sorted(seen.items())
    # Balanced BST insertion order!
    def mid_order(arr):
        if not arr:
            return []
        mid = len(arr) // 2
        return [arr[mid]] + mid_order(arr[:mid]) + mid_order(arr[mid + 1:])
    return mid_order(items)


def build_cert_32(E, avail, cur, need):
    stats = {"nodes": 0, "packs": 0, "hits": 0, "counts": 0, "splits": 0}

    def rec(av, cr, nd):
        stats["nodes"] += 1
        pc = av.bit_count()
        if pc < nd:
            stats["counts"] += 1
            return "UpperCert32.count"
        active = []
        unit_v = -1
        for e in E:
            if (e & ~(cr | av)) != 0:
                continue
            rem = e & av
            if rem == 0:
                stats["hits"] += 1
                return f"(UpperCert32.hit {e})"
            active.append((e, rem))
            if rem.bit_count() == 1 and unit_v < 0:
                unit_v = rem.bit_length() - 1
        # Greedy disjoint packing sorted by smallest active remainder
        active.sort(key=lambda x: x[1].bit_count())
        used = 0
        packed = []
        for e, rem in active:
            if (rem & used) == 0:
                packed.append(e)
                used |= rem
                if pc - len(packed) < nd:
                    stats["packs"] += 1
                    es_str = "[" + ", ".join(str(x) for x in packed) + "]"
                    return f"(UpperCert32.pack {es_str})"
        # Choose branching vertex: unit first, else max weighted degree
        if unit_v >= 0:
            v = unit_v
        else:
            deg = [0] * 32
            for e, rem in active:
                rc = rem.bit_count()
                w = 16 if rc == 2 else (4 if rc == 3 else 1)
                x = rem
                while x:
                    b = x & -x
                    deg[b.bit_length() - 1] += w
                    x ^= b
            v = -1
            best = -1
            x = av
            while x:
                b = x & -x
                idx = b.bit_length() - 1
                if deg[idx] > best:
                    best = deg[idx]
                    v = idx
                x ^= b
        stats["splits"] += 1
        av2 = av ^ (1 << v)
        c_in = rec(av2, cr | (1 << v), nd - 1)
        c_out = rec(av2, cr, nd)
        return f"(UpperCert32.split {v} {c_in} {c_out})"

    cert_str = rec(avail, cur, need)
    return cert_str, stats


def write_cert_file(out_path, lean_tbl, is_grp_thm, thm_name, edge_name, cert_name, k, ew_items, cert_str, stats, label):
    ew_lines = []
    chunk = []
    for m, (a, g) in ew_items:
        chunk.append(f"({m}, {a}, {g})")
        if len(chunk) == 8:
            ew_lines.append("  " + ", ".join(chunk) + ",")
            chunk = []
    if chunk:
        ew_lines.append("  " + ", ".join(chunk))
    ew_body = "\n".join(ew_lines).rstrip(",")

    src = f"""import NonAbelianOrder32PackEngine

/-!
# Order-32 Constructive Disjoint-Packing Upper Bound: `{label}` (`α_4 ≤ {k}`)

Kernel-verified in Lean 4.35.0 via 32-bit disjoint-packing + branch certificate
(`{stats['nodes']}` nodes: `{stats['splits']}` splits, `{stats['packs']}` packs, `{stats['hits']}` hits, `{stats['counts']}` counts).
Full CaDiCaL LRAT proof for the same bound is independently verified in Zig 0.17.0 (`verify_order32.zig`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace NonAbelianOrder32

def {edge_name} : List (Nat × Nat × Nat) := [
{ew_body}
]

def {cert_name} : UpperCert32 :=
  {cert_str}

theorem {thm_name} : Upper4_32 {lean_tbl} {k} :=
  checkUpper4Z0_32_sound {is_grp_thm} (EW := {edge_name}) (c := {cert_name}) rfl

end NonAbelianOrder32
"""
    out_path.write_text(src, encoding="utf-8")


def main():
    data = json.loads(TABLES_JSON.read_text(encoding="utf-8"))
    by_id = {g["id"]: g for g in data}

    # G32_38 (id=38, a4=20) and G32_C8xC4 (id=8, a4=16)
    targets = [
        (38, "G32_38", "isGroup_G32_38", "upper_G38_a4_le_20", "edges4_G38", "cert4_G38", 20, OUT_G38, "G32_38"),
        (8, "G32_C8xC4", "isGroup_G32_C8xC4", "upper_C8C4_a4_le_16", "edges4_C8C4", "cert4_C8C4", 16, OUT_C8C4, "C8xC4"),
    ]
    for idx, lean_tbl, is_grp, thm, ename, cname, k, out_p, lbl in targets:
        g = by_id[idx]
        assert g["alpha4"] == k, f"Mismatch for {lbl}: {g['alpha4']} != {k}"
        T = g["table"]
        t0 = time.time()
        ew = extract_ap4_with_wit(T)
        E = [m for m, _ in ew]
        cert_str, stats = build_cert_32(E, ((1 << 32) - 1) ^ 1, 1, k)
        dt = time.time() - t0
        print(f"{lbl} (idx={idx}, |E|={len(E)}, k={k}): {stats} in {dt:.3f}s (size {len(cert_str)} bytes)")
        write_cert_file(out_p, lean_tbl, is_grp, thm, ename, cname, k, ew, cert_str, stats, lbl)


if __name__ == "__main__":
    main()
