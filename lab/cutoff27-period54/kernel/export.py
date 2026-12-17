"""Render the RUP additions as Lean data. Deletions are optional for RUP."""
from pathlib import Path


def steps(path):
    for line in path.read_text(encoding="ascii").splitlines():
        fields = line.split()
        if fields[1] == "d":
            continue
        cid, *numbers = map(int, fields)
        mid = numbers.index(0)
        literals = numbers[:mid]
        hints = numbers[mid + 1:-1]
        if numbers[-1] != 0 or not hints or min(hints) <= 0 or max(hints) >= cid:
            raise ValueError(f"Expected a backward RUP trace at {cid}")
        encoded = [2 * (abs(x) - 1) + int(x < 0) for x in literals]
        yield f"  .add {cid} {encoded} {hints}".replace(", ", ",")


def render(tail, directory):
    proof = list(steps(directory / f"orbit-{tail}.lrat"))
    if " [] " not in proof[-1]:
        raise ValueError("The last addition must be the empty clause.")
    header = f"""import Cycle54Blocks

/-! Generated RUP evidence for the rooted case with tail {tail}. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 4096
namespace Cycle54
open LeanLRAT
"""
    sections = [header]
    names = []
    for offset in range(0, len(proof), 48):
        name = f"tail{tail}part{offset // 48}"
        names.append(name)
        entries = ",\n".join(proof[offset:offset+48])
        sections.append(f"private def {name} : List LRATStep := [\n{entries}]\n")
    sections.append(f"private def db0 := loadClauses .empty 1 (rootCNF {tail})\n")
    blocks = [names[i:i+8] for i in range(0, len(names), 8)]
    for i, group in enumerate(blocks):
        sections.append(f"private def block{i} : List LRATStep := {' ++ '.join(group)}\n")
        if i+1 < len(blocks):
            sections.append(f"private theorem ok{i} : validPrefix db{i} block{i} = true := by decide +kernel\n")
            sections.append(f"private def db{i+1} := after db{i} block{i}\n")
        else:
            sections.append(f"private theorem ok{i} : checkSteps db{i} false block{i} = true := by decide +kernel\n")
    rest = f"block{len(blocks)-1}"
    term = f"ok{len(blocks)-1}"
    for i in reversed(range(len(blocks)-1)):
        term = f"joinChecks (ys := {rest}) ok{i} (\n    {term})"
        rest = f"(block{i} ++ {rest})"
    sections.append(f"""private def trace{tail} : List LRATStep :=
  {rest}

private theorem accepted{tail} :
    checkLRAT 1909 (rootCNF {tail}) trace{tail} = true :=
  {term}

theorem exclude{tail} (β : Nat → Bool) : ¬ evalCNF β (rootCNF {tail}) = true :=
  lrat_unsat_sound 1909 (rootCNF {tail}) trace{tail} accepted{tail} β

#print axioms exclude{tail}
end Cycle54
""")
    return "\n".join(sections)


if __name__ == "__main__":
    for t in (8, 12, 15):
        Path(f"Cycle54Tail{t}.lean").write_bytes(render(t, Path("build")).encode())
