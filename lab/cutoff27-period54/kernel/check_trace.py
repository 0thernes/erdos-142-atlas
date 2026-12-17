"""Check all five exported RUP traces using only Python's standard library.

This is an independent computation. The Lean theorem uses the Lean checker.
"""
from pathlib import Path
import re
from generate import formula


def read_trace(path):
    for row in path.read_text(encoding="utf8").splitlines():
        if not row.lstrip().startswith(".add"):
            continue
        match = re.fullmatch(r"  \.add (\d+) \[([0-9,]*)\] \[([0-9,]+)\](?:,|\])", row)
        if not match:
            raise ValueError("malformed addition")
        cid, encoded, hints = match.groups()
        literals = [(-1 if x % 2 else 1) * (1 + x // 2)
                    for x in map(int, encoded.split(","))] if encoded else []
        yield int(cid), literals, list(map(int, hints.split(",")))


def replay(rows, proof):
    nvars = max(abs(x) for row in rows for x in row)
    clauses = {i: frozenset(row) for i, row in enumerate(rows, 1)}
    latest, steps, hints, closed = len(rows), 0, 0, False
    for cid, clause, ids in proof:
        if closed or cid <= latest or not ids or any(not 1 <= abs(x) <= nvars for x in clause):
            raise ValueError(f"bad addition at {cid}")
        # Falsify the proposed clause, then propagate the indicated unit clauses.
        false = set(clause)
        for j, hint in enumerate(ids):
            if hint not in clauses:
                raise ValueError(f"missing clause {hint}")
            remaining = clauses[hint] - false
            if j == len(ids) - 1:
                if remaining:
                    raise ValueError(f"no final conflict at {cid}")
            elif len(remaining) == 1:
                x, = remaining
                if -x in false:
                    raise ValueError(f"satisfied clause {hint} at {cid}")
                false.add(-x)
            else:
                raise ValueError(f"non-unit hint {hint} at {cid}")
        clauses[cid] = frozenset(clause)
        latest, closed = cid, not clause
        steps += 1
        hints += len(ids)
    if not closed:
        raise ValueError("missing final empty clause")
    return steps, hints


def cases(directory):
    cap = directory / "Cap27.lean"
    stream = read_trace(cap if cap.is_file() else directory / "boundary" / cap.name)
    for t in (2, 3):
        part = []
        for row in stream:
            part.append(row)
            if not row[1]:
                break
        yield t, part
    if next(stream, None) is not None:
        raise ValueError("excess short-cycle additions")
    for t in (8, 12, 15):
        yield t, list(read_trace(directory / f"Cycle54Tail{t}.lean"))


def main():
    for t, proof in cases(Path(__file__).resolve().parent):
        rows = formula(t)
        steps, hints = replay(rows, proof)
        print(t, len(rows), steps, hints, flush=True)
        for broken in (proof[:-1], [(len(rows)+1, [], [1])], proof + proof[-1:]):
            try:
                replay(rows, broken)
            except ValueError:
                continue
            raise AssertionError("accepted invalid proof")
    print("Verified five traces and rejected all fifteen negative controls.")


if __name__ == "__main__":
    main()
