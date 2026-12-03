#!/usr/bin/env python3
"""Generate ultra-fast bitmask + explicit-witness balanced-Trie Lean 4 proofs for Maker-Breaker 4-AP:
  - lean/MakerBreaker4AP_MF.lean        (N = 12 Breaker 316 nodes + N = 13 Maker 160 nodes)
  - lean/MakerBreaker4AP_BF17.lean      (N = 17 Maker 3,844 nodes)
  - lean/MakerBreaker4AP_BF16_Data.lean (N = 16 Breaker 7,948-node Trie definition)
  - lean/MakerBreaker4AP_BF16_A.lean    (N = 16 Breaker chunks 0..half)
  - lean/MakerBreaker4AP_BF16_B.lean    (N = 16 Breaker chunks half..end)
  - lean/MakerBreaker4AP_BF16.lean      (N = 16 Breaker combined theorem)
  - lean/MakerBreaker4AP.lean           (Master theorem: MF ↔ 13 ≤ N, BF ↔ 17 ≤ N, + 5-AP ES bounds)
Pure kernel `by decide`, zero `native_decide`, zero `sorry`.
"""
from __future__ import annotations

import json
import sys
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
                    prefix: str, defs: list[str], path_tag: str = "", private: bool = True) -> str:
    if not items:
        return "Trie.empty"
    if len(items) == 1:
        return f"(Trie.leaf {items[0][1]})"
    if bit == split_depth and len(items) > 8:
        sub_expr = build_trie_expr(items, bit, -1, prefix, defs, path_tag, private)
        dname = f"{prefix}_sub_{path_tag}"
        vis = "private " if private else ""
        defs.append(f"{vis}def {dname} : Trie DAGNode :=\n  {sub_expr}")
        return dname
    left = [(i, v) for i, v in items if ((i >> bit) & 1) == 0]
    right = [(i, v) for i, v in items if ((i >> bit) & 1) == 1]
    le = build_trie_expr(left, bit + 1, split_depth, prefix, defs, path_tag + "0", private)
    re = build_trie_expr(right, bit + 1, split_depth, prefix, defs, path_tag + "1", private)
    return f"(Trie.node {le} {re})"


def emit_dispatch(chunks: list[tuple[int, int, str]], is_maker: bool, lo_idx: int, hi_idx: int, indent: str) -> list[str]:
    if lo_idx + 1 == hi_idx:
        _, _, cname = chunks[lo_idx]
        spec = "verifyMakerFastRange_spec" if is_maker else "verifyBreakerFastRange_spec"
        return [f"{indent}exact {spec} {cname} i (by omega) (by omega)"]
    mid = (lo_idx + hi_idx) // 2
    pivot = chunks[mid][0]
    out = [f"{indent}by_cases h_{lo_idx}_{hi_idx} : i < {pivot}"]
    out.append(f"{indent}·")
    out.extend(emit_dispatch(chunks, is_maker, lo_idx, mid, indent + "  "))
    out.append(f"{indent}·")
    out.extend(emit_dispatch(chunks, is_maker, mid, hi_idx, indent + "  "))
    return out


def emit_bf16_split(repo: Path, c16: dict, chunk_size: int = 128):
    N = c16["N"]
    k = c16["k"]
    root = c16["root"]
    nodes = c16["nodes"]
    n = len(nodes)
    assert root == n - 1
    assert nodes[root]["M"] == 0 and nodes[root]["B"] == 0 and (not nodes[root]["turn"])

    name = "k4_N16_bf"
    items = [(idx, emit_node(nd)) for idx, nd in enumerate(nodes)]
    sub_defs: list[str] = []
    top_expr = build_trie_expr(items, 0, 6, f"trie_{name}", sub_defs, private=False)

    # 1. Data module
    data_lines = [
        "import ErdosSelfridgeKAP",
        "",
        "set_option autoImplicit false",
        "",
        "open ErdosSelfridgeKAP",
        "",
        "namespace MakerBreaker4AP",
        "",
        f"def masks_{name} : List Nat := (allLines {k} {N}).map listMask",
        f"def pairs_{name} : List (List Nat × Nat) := (allLines {k} {N}).map fun L => (L, listMask L)",
        *sub_defs,
        f"def trie_{name} : Trie DAGNode :=",
        f"  {top_expr}",
        "",
        "end MakerBreaker4AP",
        "",
    ]
    (repo / "lean" / "MakerBreaker4AP_BF16_Data.lean").write_text("\n".join(data_lines), encoding="utf-8")

    # 2. Split chunks into A and B
    chunks: list[tuple[int, int, str]] = []
    for lo in range(0, n, chunk_size):
        length = min(chunk_size, n - lo)
        chunks.append((lo, length, f"{name}_chk_{lo}"))
    mid = len(chunks) // 2
    chunks_a = chunks[:mid]
    chunks_b = chunks[mid:]
    pivot = chunks_b[0][0]

    def write_chunk_mod(mod_name: str, sub_chunks: list[tuple[int, int, str]], lo_bound: int, hi_bound: int, thm_name: str):
        lines = [
            "import ErdosSelfridgeKAP",
            "import MakerBreaker4AP_BF16_Data",
            "",
            "set_option autoImplicit false",
            "set_option maxHeartbeats 2000000",
            "",
            "open ErdosSelfridgeKAP",
            "",
            "namespace MakerBreaker4AP",
            "",
        ]
        for lo, length, cname in sub_chunks:
            lines.append(
                f"private theorem {cname} : verifyBreakerFastRange {k} {N} masks_{name} pairs_{name} trie_{name} {lo} {length} = true := by decide"
            )
        lines.append("")
        lines.append(
            f"theorem {thm_name} : ∀ i : Nat, {lo_bound} ≤ i → i < {hi_bound} → "
            f"checkBreakerNodeFast {k} {N} ((allLines {k} {N}).map listMask) "
            f"((allLines {k} {N}).map fun L => (L, listMask L)) trie_{name} i = true := by"
        )
        lines.append("  intro i hlo hhi")
        lines.extend(emit_dispatch(sub_chunks, False, 0, len(sub_chunks), "  "))
        lines.append("")
        lines.append("end MakerBreaker4AP")
        lines.append("")
        (repo / "lean" / f"{mod_name}.lean").write_text("\n".join(lines), encoding="utf-8")

    write_chunk_mod("MakerBreaker4AP_BF16_A", chunks_a, 0, pivot, "k4_N16_bf_partA")
    write_chunk_mod("MakerBreaker4AP_BF16_B", chunks_b, pivot, n, "k4_N16_bf_partB")

    # 3. Combine A + B into MakerBreaker4AP_BF16.lean
    root_nd = emit_node(nodes[root])
    comb = f"""import ErdosSelfridgeKAP
import MakerBreaker4AP_BF16_Data
import MakerBreaker4AP_BF16_A
import MakerBreaker4AP_BF16_B

set_option autoImplicit false

open ErdosSelfridgeKAP

namespace MakerBreaker4AP

private theorem k4_N16_bf_all : ∀ i : Nat, i < {n} →
    checkBreakerNodeFast {k} {N} ((allLines {k} {N}).map listMask)
      ((allLines {k} {N}).map fun L => (L, listMask L)) trie_{name} i = true := by
  intro i hi
  by_cases h : i < {pivot}
  · exact k4_N16_bf_partA i (Nat.zero_le i) h
  · exact k4_N16_bf_partB i (by omega) hi

theorem breakerWins_4_16_bf : BreakerWins 4 16 false 0 0 := by
  have hget : trie_{name}.get? {root} = some {root_nd} := rfl
  exact verifyBreakerFast_sound (k := 4) (N := 16) (n := {n}) (by decide) trie_{name} k4_N16_bf_all {root} (by decide) {root_nd} hget (disjointOn_zero 16)

end MakerBreaker4AP
"""
    (repo / "lean" / "MakerBreaker4AP_BF16.lean").write_text(comb, encoding="utf-8")
    print(f"Generated split BF16 modules ({n} nodes: A={len(chunks_a)} chunks [0..{pivot}), B={len(chunks_b)} chunks [{pivot}..{n}))!")


def main():
    repo = Path(__file__).resolve().parents[2]
    certs = Path(__file__).resolve().parent / "certs"
    c16 = json.loads((certs / "mb_k4_N16_bf_breaker.json").read_text(encoding="utf-8"))
    emit_bf16_split(repo, c16, chunk_size=128)


if __name__ == "__main__":
    main()
