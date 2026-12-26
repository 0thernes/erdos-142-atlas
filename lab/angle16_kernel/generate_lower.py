"""Emit pure Lean declarations from the existing integer level-two certificates."""
from pathlib import Path
from itertools import combinations
import gzip
import json
import sys


def packed(values, width):
    if not all(0 <= x < 1 << width for x in values):
        raise ValueError("Out of range packed entry")
    return "0x" + format(sum(x << (width*i) for i, x in enumerate(values)), "x")


def block(start, end, term, join):
    if start+1 == end:
        return term(start)
    mid = (start+end)//2
    return join(block(start, mid, term, join), block(mid, end, term, join))


def emit(path, lines):
    path.write_bytes(("\n".join(lines).rstrip()+"\n").encode("utf-8"))


def generate(root, directory, p):
    obj = {23: 69208495, 29: 84286180}[p]
    filename = root / f"primal{p}.json.gz"
    data = json.loads(gzip.decompress(filename.read_bytes()))
    if (data["p"], data["D"], data["S"]) != (p, 10000000, 100000):
        raise ValueError("Primal parameters changed")
    mu = sorted((int(k), v) for k, v in data["mu"].items())
    basis = sorted(sum(1 << j for j in xs) for k in range(3) for xs in combinations(range(p), k))
    n = len(basis)
    if len(data["L"]) != n or len(dict(mu)) != len(mu):
        raise ValueError("Invalid input dimensions")
    preamble = f"""
open Lasserre3CyclicSOS Angle16 Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel{p}
"""
    src = ["import PackedDot", preamble, """
def smallTree : Nat → Nat → IntTree
  | 0, _ => .leaf
  | n+1, v =>
    let a := (n+1)/2
    let top := v >>> (a*56)
    .node (top % 4294967296) ((top >>> 32) % 16777216)
      (smallTree ((n+1)/2) v) (smallTree (n-(n+1)/2) (top >>> 56))
termination_by n _ => n
decreasing_by all_goals omega
"""]
    proofs = [f"import Kernel{p}", preamble]

    def branch(xs, name):
        if len(xs) <= 96:
            raw = packed([k+(v << 32) for k, v in xs], 56)
            expr = f"smallTree {len(xs)} {raw}"
            body = "by decide +kernel"
        else:
            m = len(xs)//2
            k, v = xs[m]
            branch(xs[:m], name+"L")
            branch(xs[m+1:], name+"R")
            expr = f"IntTree.node {k} {v} {name}L {name}R"
            body = (f"tree_step (p := {p}) (d := 10000000) (k := {k}) (v := {v}) "
                    f"(by decide +kernel) {name}Lok {name}Rok")
        src.append(f"def {name} : IntTree := {expr}")
        proofs.append(f"theorem {name}ok : checkTree (bad {p}) 10000000 {name} = true := {body}")

    branch(mu, "tree")
    for i, (b, row) in enumerate(zip(basis, data["L"])):
        if len(row) > i+1:
            raise ValueError("A Gram row is too long")
        xs = [x+(1 << 30) for x in row]+[1 << 30]*(n-len(row))
        src.append(f"def r{i} : PackedRow := ⟨{i},{b},{packed(xs,31)},{packed(xs,80)},"
                   f"{packed(xs[::-1],80)},{sum(xs)}⟩")
    src.append("def rs := ["+",".join(f"r{i}" for i in range(n))+"]")
    src.append(f"end Kernel{p}")
    emit(directory/f"Kernel{p}.lean", src)

    def all_of(lines, label, count, width, prefix, test, full):
        parts = []
        for i in range(0, count, width):
            vs = ",".join(f"{prefix}{j}" for j in range(i, min(count, i+width)))
            th = f"{label}At{i}"
            lines.append(f"theorem {th} : [{vs}].all ({test}) = true := by decide +kernel")
            parts.append(th)
        term = block(0, len(parts), lambda i: parts[i], lambda a, b: f"(combine {a} {b})")
        lines.append(f"theorem {label} : {full}.all ({test}) = true :=\n  {term}")

    proofs.append(f"theorem head : headInfo {p} {n} 10000000 {obj} tree rs = true := by decide +kernel")
    proofs.append("theorem unique : decide (basisOf rs).Nodup = true := by decide +kernel")
    all_of(proofs, "pairs", p, 2, "", f"pairsAt {p} rs", f"(List.range {p})")
    proofs.append(f"theorem checked : header {p} {n} 10000000 {obj} tree rs = true := headJoin head pairs unique")
    proofs.append(f"end Kernel{p}")
    emit(directory/f"Preflight{p}.lean", proofs)
    gram = [f"import Kernel{p}", preamble]
    all_of(gram, "digits", n, 12, "r", f"validRow {n}", "rs")
    gram.append(f"end Kernel{p}")
    emit(directory/f"Digits{p}.lean", gram)
    rows = [f"import Kernel{p}", preamble]
    all_of(rows, "dominance", n, 6, "r",
           f"rowTest 10000000000 {n} (lookupIntTree tree) rs", "rs")
    rows.append(f"end Kernel{p}")
    emit(directory/f"Dominance{p}.lean", rows)
    top = [f"import Preflight{p}\nimport Digits{p}\nimport Dominance{p}", preamble, f"""
theorem lower_bound : ∃ μ, CyclicLasserrePos {p} 2 10000000 μ ∧
    sumList (List.range {p}) (fun x => μ (1 <<< x)) = {obj} :=
  Angle16.Packed.lower {p} {n} 10000000 {obj} tree rs checked treeok digits dominance

end Kernel{p}"""]
    emit(directory/f"Lower{p}.lean", top)


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path.cwd(), int(sys.argv[2]))
