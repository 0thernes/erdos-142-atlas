"""Check the cyclic 18-site subproblem used in the period-54 theorem.

The default check needs only Python. --generate DIR also needs python-sat
1.9.dev25 and writes a DIMACS instance and a Glucose DRUP trace.
"""
import argparse
import hashlib
import json
from itertools import combinations
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
PERIOD = 18
CUTOFF = 9
WITNESS = (9, 10, 12, 13, 15, 16, 17)


def has_progression(support):
    return any(
        all((a + j * d) % PERIOD in support for j in (1, 2, 3))
        for a in support
        for d in range(1, CUTOFF + 1)
    )


def count_eight_sets():
    # Indices wrap, even when two terms coincide. Downward closure reduces
    # an upper bound for arbitrary supports to this single cardinality.
    examined = 0
    for subset in combinations(range(PERIOD), 8):
        if not has_progression(set(subset)):
            raise ValueError(f"unexpected legal support: {subset}")
        examined += 1
    if examined != comb(PERIOD, 8):
        raise ValueError("incomplete subset enumeration")
    if len(set(WITNESS)) != 7 or has_progression(set(WITNESS)):
        raise ValueError("invalid seven-site lower witness")
    return examined


def generate(directory):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF
    from pysat.solvers import Solver

    supports = {
        tuple(sorted({(a + j * d) % PERIOD for j in range(4)}))
        for a in range(PERIOD) for d in range(1, CUTOFF + 1)
    }
    formula = CNF(from_clauses=[[-(i + 1) for i in s] for s in sorted(supports)])
    formula.extend(CardEnc.atleast(list(range(1, PERIOD + 1)), bound=8,
                                  top_id=PERIOD, encoding=EncType.totalizer).clauses)
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "cyclic18.cnf").open("w", encoding="ascii", newline="\n") as out:
        out.write(f"p cnf {formula.nv} {len(formula.clauses)}\n")
        for clause in formula.clauses:
            out.write(" ".join(map(str, clause)) + " 0\n")
    with Solver(name="glucose4", bootstrap_with=formula.clauses, with_proof=True) as solver:
        if solver.solve():
            raise ValueError("unexpected satisfiable threshold")
        proof = solver.get_proof()
    if not proof or proof[-1].strip() != "0":
        raise ValueError("missing empty clause")
    (directory / "cyclic18.drup").write_text("\n".join(proof) + "\n",
                                               encoding="ascii", newline="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=Path, metavar="DIR")
    args = parser.parse_args()
    examined = count_eight_sets()
    if args.generate:
        generate(args.generate)
    else:
        receipt = json.loads((HERE / "receipt.json").read_text(encoding="utf-8"))
        for name in ("cyclic18.cnf", "cyclic18.drup", "cyclic18.lrat"):
            actual = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            if actual != receipt["sha256"][name]:
                raise ValueError(f"SHA-256 mismatch for {name}")
    print(f"All {examined} eight-site supports contain a four-term progression.")
    print(f"The seven-site support {WITNESS} avoids every step from 1 through 9.")


if __name__ == "__main__":
    main()

