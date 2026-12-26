"""Construct Lean proof terms for the short anchored dual certificates."""
from itertools import combinations
import json
from pathlib import Path
import sys

from generate_lower import block, emit


def generate(root, directory, p):
    obj = {23: 69208495, 29: 84286180}[p]
    data = json.loads((root / f"anchor{p}.json").read_bytes())
    if data["p"] != p or data["orbits"][:2] != [1, 3]:
        raise ValueError("Invalid anchor header")
    reps = [0] + data["orbits"]
    q = -data["tot"][1]
    n = q + (p-1)*data["tot"][0]
    weight = q*p*(p-1)
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    h = data["H"][1]

    def image(s, a, b=0):
        return sum(1 << ((a*i+b) % p) for i in range(p) if s >> i & 1)

    def cycle(s):
        out = [s]
        t = image(s, h)
        while t != s:
            out.append(t)
            t = image(t, h)
        if set(out) != {image(s, a) for a in data["H"]}:
            raise ValueError("Unexpected multiplier cycle")
        return out

    images = {}
    for j, s in enumerate(reps):
        for a in range(1, p):
            for b in range(p):
                t = image(s, a, b)
                images.setdefault(t, (inv[a], (-inv[a]*b) % p, j))

    def witness(s):
        if s in images:
            a, b, k = images[s]
            if image(s, a, b) != reps[k]:
                raise ValueError("Affine image mismatch")
            return f".orb {a} {b} {k}", k
        for a, c in combinations((i for i in range(p) if s >> i & 1), 2):
            b = (a+c)*inv[2] % p
            if s >> b & 1:
                return f".ap3 {a} {b} {c}", None
        raise ValueError("Unrepresented allowed mask")

    def atoms(mask, c, d, e):
        return [(t, c, d, e) for t in cycle(mask)]

    groups = [atoms(s, c, d, 0) for s, c, d in zip(data["basis"], *data["terms"], strict=True)]
    groups.append(atoms(0, 0, 0, -n))
    unseen = {1 << i for i in range(p)}
    while unseen:
        s = min(unseen)
        groups.append(atoms(s, 0, 0, q))
        unseen -= set(cycle(s))
    cols = sum(groups, [])
    pre = f"""
open Lasserre3CyclicSOS Angle16.Anchor Angle16.Packed
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
set_option Elab.async false
namespace Kernel{p}
"""
    src = ["import Anchor\nimport PackedDot", pre, f"def inv : List Nat := {inv}",
           f"def reps : List Nat := {reps}", f"def W : Int := {weight}"]

    def atom(a):
        return "⟨" + ",".join(str(x) for x in a) + "⟩"

    coeffs = [0]*len(reps)
    for j, g in enumerate(groups):
        s, c, d, e = g[0]
        trace = []
        totals = [0]*len(reps)
        for t, u, v, w in cols:
            term, k = witness(s | t)
            trace.append(term)
            if k is not None:
                totals[k] += weight*(c*u+d*v) + e*w
        for k, v in enumerate(totals):
            coeffs[k] += len(g)*v
        tail = ",".join(map(atom, g[1:]))
        src.extend([f"def g{j} : Block := ⟨{atom(g[0])}, [{tail}],",
                    "  ["+",".join(trace)+"],", f"  {totals}⟩"])
    if coeffs != [n*n, -n*q*p, 0] + [x*weight for x in data["tot"][2:]]:
        raise ValueError("Residual mismatch")
    src.append("def bs := ["+",".join(f"g{i}" for i in range(len(groups)))+"]")
    src.append("def cs := bs.flatMap Block.cols")
    src.append(f"end Kernel{p}")
    emit(directory/f"Squares{p}.lean", src)

    test = f"checkRow {p} inv reps W cs"
    lines = [f"import Squares{p}", pre,
             f"theorem cycleCheck : shape {p} {h} inv reps W {n} bs = true := by decide +kernel",
             f"theorem signCheck : targets {p} reps {n} {q} bs = true := by decide +kernel"]
    for j in range(len(groups)):
        lines.append(f"theorem checkedRow{j} : [g{j}].all ({test}) = true := by decide +kernel")
    term = block(0, len(groups), lambda i: f"checkedRow{i}", lambda a, b: f"(combine {a} {b})")
    lines.append(f"theorem orbitRows : bs.all ({test}) = true :=\n  {term}")
    lines.append(f"""
theorem upper_bound (D : Int) (μ : Nat → Int) (hm : CyclicLasserrePos {p} 3 D μ) :
    {q} * sumList (List.range {p}) (fun i => μ (1 <<< i)) ≤ {n} * D :=
  Angle16.Anchor.upper cycleCheck signCheck orbitRows D μ hm

end Kernel{p}""")
    emit(directory/f"Upper{p}.lean", lines)
    final = [f"import Upper{p}\nimport Lower{p}", pre, f"""
theorem gap : Angle16.Gap {p} {n} {q} 10000000 {obj} :=
  ⟨upper_bound, lower_bound, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Kernel{p}

#print axioms Kernel{p}.lower_bound
#print axioms Kernel{p}.upper_bound
#print axioms Kernel{p}.gap"""]
    emit(directory/f"Gap{p}.lean", final)
    return {"atoms": len(cols), "cycles": len(groups), "products": len(cols)**2,
            "checked": len(cols)*len(groups), "representatives": len(reps),
            "numerator": n, "denominator": q, "objective": obj, "weight": weight}


if __name__ == "__main__":
    print(generate(Path(sys.argv[1]), Path.cwd(), int(sys.argv[2])))
