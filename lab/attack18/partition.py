"""Replay and compare the high rows in disjoint low-five-bit classes.

    python -B partition.py ./halves ./halves_rust 9 /path/to/records

The output directory must be private to this run. On restart, previously
successful records with the same binary hash and arguments are reused.
Use verify.py for the unpartitioned enumeration.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(exe):
    return hashlib.sha256(exe.read_bytes()).hexdigest()


def header(budget):
    return [f"max_deletions {budget}",
            "left_del viable_masks forced_fit_33 right_completions tail_nodes"]


def parse(output, budget, first, last, *prefix):
    head = header(budget)
    if prefix:
        require(len(prefix) == 1 and 0 <= prefix[0] < 32 and first >= 7, "invalid class")
        head.append(f"keep_low5 {prefix[0]}")
    lines = output.splitlines()
    require(lines[:len(head)] == head and lines[-1:] == ["PARTIAL"]
            and len(lines) == len(head) + last - first + 2, "bad partition header or length")
    result = {}
    for k, line in enumerate(lines[len(head):-1], first):
        row = list(map(int, line.split()))
        require(len(row) == 5 and row[0] == k and min(row) >= 0, "wrong partition row")
        result[k] = row[1:]
    return result


def run_one(exe, args, path, pin):
    if path.exists():
        obj = json.loads(path.read_text(encoding="utf8"))
    else:
        proc = subprocess.run([str(exe), *map(str, args)], capture_output=True, encoding="utf8")
        if proc.returncode:
            print(proc.stdout, proc.stderr, file=sys.stderr)
            raise SystemExit(proc.returncode)
        obj = {"binary": pin, "args": list(args), "stdout": proc.stdout}
        parse(proc.stdout, *args)
        require(digest(exe) == pin, "binary changed during replay")
        tmp = path.with_suffix(".writing")
        tmp.write_text(json.dumps(obj, sort_keys=True) + "\n", encoding="utf8")
        tmp.replace(path)
    require(obj["binary"] == pin and obj["args"] == list(args), f"stale record {path}")
    return parse(obj["stdout"], *args)


def replay(executables, budget, out):
    require(8 <= budget <= 14, "supported budgets are 8 through 14")
    left, right = (Path(p).resolve(strict=True) for p in executables)
    require(not left.samefile(right), "need both implementations")
    pins = [digest(left), digest(right)]
    require(pins[0] != pins[1], "the executables are identical")
    out.mkdir(exist_ok=True)
    # k=10 begins the expensive range for budget 14. Keep at least one
    # partitioned row for controls at smaller budgets.
    first = min(10, budget - 1)
    jobs = [(budget, first, budget, p) for p in range(32)] + [(budget, 0, first-1)]
    totals = [[0] * 4 for _ in range(budget + 1)]
    seen = [set() for _ in totals]
    for args in jobs:
        stem = "-".join(map(str, args))
        rows = [run_one(exe, args, out / f"{i}-{stem}.json", pins[i])
                for i, exe in enumerate((left, right))]
        require(rows[0] == rows[1], f"disagreement at {args}")
        key = args[3] if len(args) == 4 else None
        for k, counts in rows[0].items():
            require(key not in seen[k], f"duplicate class {k}, {key}")
            seen[k].add(key)
            totals[k] = [a+b for a, b in zip(totals[k], counts)]
    for k, keys in enumerate(seen):
        require(keys == (set(range(32)) if k >= first else {None}), f"incomplete row {k}")
    require(pins == [digest(left), digest(right)], "binary changed")
    lines = header(budget) + [" ".join(map(str, [k, *v])) for k, v in enumerate(totals)]
    return "\n".join(lines + ["EXHAUSTED", ""])


if __name__ == "__main__":
    cpp, rust, d, directory = sys.argv[1:]
    print(replay((cpp, rust), int(d), Path(directory)), end="")
