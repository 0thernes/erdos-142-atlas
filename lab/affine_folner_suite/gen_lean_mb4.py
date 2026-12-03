#!/usr/bin/env python3
"""Generate ultra-fast bitmask + explicit-witness balanced-Trie Lean 4 proofs for Maker-Breaker 4-AP:
  - lean/MakerBreaker4AP_MF.lean   (N = 12 Breaker 316 nodes + N = 13 Maker 160 nodes)
  - lean/MakerBreaker4AP_BF17.lean (N = 17 Maker 3,844 nodes)
  - lean/MakerBreaker4AP_BF16.lean (N = 16 Breaker 11,643 nodes)
  - lean/MakerBreaker4AP.lean      (Master theorem: MF ↔ 13 ≤ N, BF ↔ 17 ≤ N, plus 5-AP ES bounds)
Pure kernel `by decide`, zero `native_decide`, zero `sorry`.
"""
from __future__ import annotations

import json
from pathlib import Path


def emit_node(nd: dict) -> str:
    turn = "true" if nd["turn"] else "false"
    M = nd["M"]
    B = nd["B"]
    kind = nd["kind"]
    mv = nd.get("mv", 0)
    child = nd.get("child", 0)
    flip = "true" if nd.get("flip", False) else "false"
    brs = nd.get("branches", [])
    br_str = "[" + ", ".join(f"({x},{c},{'true' if f else 'false'})" for x, c, f in brs) + "]"
    return f"⟨{turn},{M},{B},{kind},{mv},{child},{flip},{br_str}⟩"


def build_trie_expr(items: list[tuple[int, str]], bit: int, split_depth: int,
                    prefix: str, defs: list[str], path_tag: str = "") -> str:
    if not items:
        return "Trie.empty"
    if len(items) == 1:
        return f"(Trie.leaf {items[0][1]})"
    if bit == split_depth and len(items) > 8:
        sub_expr = build_trie_expr(items, bit, -1, prefix, defs, path_tag)
        dname = f"{prefix}_sub_{path_tag}"
        defs.append(f"private def {dname} : Trie DAGNode :=\n  {sub_expr}")
        return dname
    left = [(i, v) for i, v in items if ((i >> bit) & 1) == 0]
    right = [(i, v) for i, v in items if ((i >> bit) & 1) == 1]
    le = build_trie_expr(left, bit + 1, split_depth, prefix, defs, path_tag + "0")
    re = build_trie_expr(right, bit + 1, split_depth, prefix, defs, path_tag + "1")
    return f"(Trie.node {le} {re})"


def emit_trie_section(name: str, cert: dict, is_maker: bool, chunk_size: int = 128,
                      split_depth: int = 5) -> str:
    N = cert["N"]
    k = cert["k"]
    root = cert["root"]
    nodes = cert["nodes"]
    n = len(nodes)
    assert root == n - 1
    assert nodes[root]["M"] == 0 and nodes[root]["B"] == 0
    init_turn = "true" if cert["init_maker_turn"] else "false"
    assert nodes[root]["turn"] == cert["init_maker_turn"]

    items = [(idx, emit_node(nd)) for idx, nd in enumerate(nodes)]
    sub_defs: list[str] = []
    top_expr = build_trie_expr(items, 0, split_depth if n > 500 else -1, f"trie_{name}", sub_defs)

    lines: list[str] = []
    lines.append(f"private def masks_{name} : List Nat := (allLines {k} {N}).map listMask")
    if not is_maker:
        lines.append(f"private def pairs_{name} : List (List Nat × Nat) := (allLines {k} {N}).map fun L => (L, listMask L)")
    lines.extend(sub_defs)
    lines.append(f"private def trie_{name} : Trie DAGNode :=")
    lines.append(f"  {top_expr}")
    lines.append("")

    chunks: list[tuple[int, int, str]] = []
    for lo in range(0, n, chunk_size):
        length = min(chunk_size, n - lo)
        cname = f"{name}_chk_{lo}"
        chunks.append((lo, length, cname))
        if is_maker:
            lines.append(
                f"private theorem {cname} : verifyMakerFastRange {N} masks_{name} trie_{name} {lo} {length} = true := by decide"
            )
        else:
            lines.append(
                f"private theorem {cname} : verifyBreakerFastRange {k} {N} masks_{name} pairs_{name} trie_{name} {lo} {length} = true := by decide"
            )
    lines.append("")

    def emit_dispatch(lo_idx: int, hi_idx: int, indent: str) -> list[str]:
        if lo_idx + 1 == hi_idx:
            _, _, cname = chunks[lo_idx]
            spec = "verifyMakerFastRange_spec" if is_maker else "verifyBreakerFastRange_spec"
            return [f"{indent}exact {spec} {cname} i (by omega) (by omega)"]
        mid = (lo_idx + hi_idx) // 2
        pivot = chunks[mid][0]
        out = [f"{indent}by_cases h_{lo_idx}_{hi_idx} : i < {pivot}"]
        out.append(f"{indent}·")
        out.extend(emit_dispatch(lo_idx, mid, indent + "  "))
        out.append(f"{indent}·")
        out.extend(emit_dispatch(mid, hi_idx, indent + "  "))
        return out

    if is_maker:
        lines.append(
            f"private theorem {name}_all : ∀ i : Nat, i < {n} → "
            f"checkMakerNodeFast {N} ((allLines {k} {N}).map listMask) trie_{name} i = true := by"
        )
    else:
        lines.append(
            f"private theorem {name}_all : ∀ i : Nat, i < {n} → "
            f"checkBreakerNodeFast {k} {N} ((allLines {k} {N}).map listMask) "
            f"((allLines {k} {N}).map fun L => (L, listMask L)) trie_{name} i = true := by"
        )
    lines.append("  intro i hi")
    lines.extend(emit_dispatch(0, len(chunks), "  "))
    lines.append("")

    root_nd = emit_node(nodes[root])
    if is_maker:
        lines.append(f"theorem makerWins_4_{N}_{'mf' if cert['init_maker_turn'] else 'bf'} : MakerWins 4 {N} {init_turn} 0 0 := by")
        lines.append(f"  have hget : trie_{name}.get? {root} = some {root_nd} := rfl")
        lines.append(f"  exact verifyMakerFast_sound (k := 4) (N := {N}) (n := {n}) (by decide) trie_{name} {name}_all {root} (by decide) {root_nd} hget")
    else:
        lines.append(f"theorem breakerWins_4_{N}_{'mf' if cert['init_maker_turn'] else 'bf'} : BreakerWins 4 {N} {init_turn} 0 0 := by")
        lines.append(f"  have hget : trie_{name}.get? {root} = some {root_nd} := rfl")
        lines.append(f"  exact verifyBreakerFast_sound (k := 4) (N := {N}) (n := {n}) (by decide) trie_{name} {name}_all {root} (by decide) {root_nd} hget (disjointOn_zero {N})")
    lines.append("")
    return "\n".join(lines)


def main():
    repo = Path(__file__).resolve().parents[2]
    certs = Path(__file__).resolve().parent / "certs"
    c12 = json.loads((certs / "mb_k4_N12_mf_breaker.json").read_text(encoding="utf-8"))
    c13 = json.loads((certs / "mb_k4_N13_mf_maker.json").read_text(encoding="utf-8"))
    c16 = json.loads((certs / "mb_k4_N16_bf_breaker.json").read_text(encoding="utf-8"))
    c17 = json.loads((certs / "mb_k4_N17_bf_maker.json").read_text(encoding="utf-8"))

    header = """import ErdosSelfridgeKAP

set_option autoImplicit false
set_option maxHeartbeats 2000000

open ErdosSelfridgeKAP

"""
    mf_path = repo / "lean" / "MakerBreaker4AP_MF.lean"
    mf_path.write_text(
        header
        + "namespace MakerBreaker4AP\n\n"
        + emit_trie_section("k4_N12_mf", c12, is_maker=False, chunk_size=128, split_depth=3)
        + emit_trie_section("k4_N13_mf", c13, is_maker=True, chunk_size=128, split_depth=3)
        + "end MakerBreaker4AP\n",
        encoding="utf-8",
    )

    bf17_path = repo / "lean" / "MakerBreaker4AP_BF17.lean"
    bf17_path.write_text(
        header
        + "namespace MakerBreaker4AP\n\n"
        + emit_trie_section("k4_N17_bf", c17, is_maker=True, chunk_size=128, split_depth=5)
        + "end MakerBreaker4AP\n",
        encoding="utf-8",
    )

    bf16_path = repo / "lean" / "MakerBreaker4AP_BF16.lean"
    bf16_path.write_text(
        header
        + "namespace MakerBreaker4AP\n\n"
        + emit_trie_section("k4_N16_bf", c16, is_maker=False, chunk_size=128, split_depth=6)
        + "end MakerBreaker4AP\n",
        encoding="utf-8",
    )

    print(f"Generated FAST bitmask+witness Lean 4 files: MF ({c12['num_nodes']}+{c13['num_nodes']}), "
          f"BF17 ({c17['num_nodes']}), BF16 ({c16['num_nodes']})!")


if __name__ == "__main__":
    main()
