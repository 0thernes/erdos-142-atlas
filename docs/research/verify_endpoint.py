"""Compare Eshkol's four result rows to an independent AP-mask enumeration."""
import argparse
from itertools import combinations
from pathlib import Path
import re
import subprocess

CASES = [(7, 4), (9, 5), (11, 6), (15, 8)]


def reference(n, k):
    edges = []
    for sites in combinations(range(n), k):
        if len({b - a for a, b in zip(sites, sites[1:])}) == 1:
            edges.append(sum(1 << site for site in sites))
    sizes = [mask.bit_count() for mask in range(1 << n)
             if all((mask & edge) != edge for edge in edges)]
    optimum = max(sizes)
    return n, k, 1 << n, len(sizes), optimum, sizes.count(optimum)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--output", type=Path, help="compare output from a separate Eshkol run")
    selection.add_argument("--compiler", default="eshkol-run", help="path to the Eshkol executable")
    args = parser.parse_args()
    if args.output:
        output = args.output.read_text(encoding="utf-8-sig")
    else:
        program = Path(__file__).resolve().with_name("endpoint.esk")
        process = subprocess.run([args.compiler, "--no-stdlib", "-r", str(program)],
                                 text=True, stdout=subprocess.PIPE, check=True)
        output = process.stdout
    rows = [tuple(map(int, line.strip()[1:-1].split())) for line in output.splitlines()
            if re.fullmatch(r"\(\d+( \d+){5}\)", line.strip())]
    expected = [reference(*pair) for pair in CASES]
    if rows != expected:
        raise SystemExit(f"Mismatch: expected {expected}, observed {rows}")
    for row in rows:
        print(*row)
    print("PASS: all four counts match independently")


if __name__ == "__main__":
    main()
