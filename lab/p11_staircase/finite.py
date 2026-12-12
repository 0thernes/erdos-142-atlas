"""Independent finite control for P11. Python 3.9+ and python-sat.
Zero-based sites. The CSV stores an attaining set as a hexadecimal bit mask.
An UNSAT result uses the local solver, without an archived proof trace.
"""
import csv
import sys
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def clauses(n, k):
    for step in range(1, (n-1)//(k-1) + 1):
        for start in range(n - (k-1)*step):
            yield [-(start + j*step + 1) for j in range(k)]


def valid(mask, n, k, size):
    if not (0 <= mask < 1 << n and bin(mask).count("1") == size):
        return False
    for d in range(1, n // (k-1) + 1):
        common = mask
        for j in range(1, k):
            common &= mask >> (j*d)
        if common:
            return False
    return True


def search(k, n, size, solver):
    # At most n-size holes, variables 1..n mean occupied.
    enc = CardEnc.atmost(lits=list(range(-1, -n-1, -1)), bound=n-size,
                         encoding=EncType.seqcounter)
    with Solver(name=solver, bootstrap_with=list(clauses(n, k)) + enc.clauses) as sat:
        if not sat.solve():
            return None
        return sum(1 << (x-1) for x in sat.get_model() if 1 <= x <= n)


def main():
    path = Path(__file__).with_name("finite.csv")
    write = sys.argv[1:] == ["--write"]
    if write:
        out = path.open("w", encoding="ascii", newline="")
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("k", "N", "size", "mask_hex"))
    else:
        rows = iter(csv.DictReader(path.read_text("ascii").splitlines()))
    for k in range(3, 17):
        size = k - 1
        mask = (1 << size) - 1
        for n in range(k, 65):
            # Extension by one site can increase the optimum by at most one.
            candidate = search(k, n, size+1, "cadical195" if write else "glucose42")
            if candidate is not None:
                size += 1
                mask = candidate
            if not valid(mask, n, k, size):
                raise ValueError((k, n, size, mask))
            if n < 16:
                continue
            if write:
                writer.writerow((k, n, size, format(mask, "x")))
            else:
                row = next(rows)
                if (int(row["k"]), int(row["N"]), int(row["size"])) != (k, n, size):
                    raise ValueError(row)
                if not valid(int(row["mask_hex"], 16), n, k, size):
                    raise ValueError(row)
        print(k, n, size, flush=True)
    if write:
        out.close()
    elif next(rows, None) is not None:
        raise ValueError("extra rows")


if __name__ == "__main__":
    main()
