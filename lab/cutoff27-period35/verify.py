"""Check the period-35 word and replay the finite period upper bounds."""
import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOLVER = ROOT / "lab/cutoff22-lower/period_search.cpp"
TABLE = HERE / "periods28-81.tsv"
WORD = "11101101010010100000101000100110000"


def verify_word():
    period = len(WORD)
    if period != 35 or WORD.count("1") != 14:
        raise ValueError("Incorrect period or weight")
    for start in range(period):
        for step in range(1, period):
            if all(WORD[(start + i * step) % period] == "1" for i in range(4)):
                raise ValueError(f"Forbidden progression at {start}, step {step}")
    if min(5 * WORD[:n].count("1") - 2 * n for n in range(period + 1)) != 0:
        raise ValueError("The selected rotation lost its all-prefix lower bound")
    # Each full period adds fourteen sites. At the next cutoff four copies
    # of occupied residue zero give the 0,35,70,105 counterexample.
    if any(WORD[pos % period] != "1" for pos in (0, 35, 70, 105)):
        raise ValueError("Lost the cutoff-35 obstruction")
    assert Fraction(11, 27) - Fraction(14, period) == Fraction(1, 135)


def archive_case():
    path = ROOT / "grok-dossier/certs/cyclic_k4_d22/results.jsonl"
    cases = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
    matches = [r for r in cases if (r["k"], r["D"], r["P"], r["w"]) == (4, 22, 35, 15)]
    if len(matches) != 1:
        raise ValueError("Expected the archived period-35 UNSAT record exactly once")
    case = matches[0]
    if case["cadical_exit"] != 20 or case["cake_lpr"] != "s VERIFIED UNSAT":
        raise ValueError("The archived period-35 record lacks a positive UNSAT verdict")
    if case["cnf_sha256"] != "9a13d0d3b0deec075add24958530ae161eee5543b92e9fb0a074e12dbf7d7727":
        raise ValueError("The archived period-35 input changed")


def checked_table():
    with TABLE.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if [int(row["period"]) for row in rows] != list(range(28, 82)):
        raise ValueError("The period range must be 28 through 81 without omissions or duplicates")
    for row in rows:
        period = int(row["period"])
        if (int(row["cutoff"]), int(row["threshold"])) != (27, 2 * period // 5 + 1):
            raise ValueError(f"Wrong cutoff or threshold for {period}")
        if row["outcome"] != "EXHAUSTED" or row["word"] != "-" or int(row["nodes"]) < 1:
            raise ValueError(f"Missing negative search result for {period}")
    return rows


def replay(executable, rows):
    for row in rows:
        period, weight, nodes = (int(row[key]) for key in ("period", "threshold", "nodes"))
        result = subprocess.check_output(
            [str(executable), str(period), "27", str(weight), str(nodes + 1)], text=True)
        expected = [str(period), "27", str(weight), "EXHAUSTED", str(nodes), "-"]
        if result.split() != expected:
            raise ValueError(f"Search replay differed at period {period}: {result!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--replay", action="store_true", help="compile the C++ search and repeat every row")
    group.add_argument("--solver", type=Path, help="repeat every row with the specified compiled solver")
    args = parser.parse_args()
    verify_word()
    archive_case()
    rows = checked_table()
    if args.solver:
        replay(args.solver.resolve(), rows)
    elif args.replay:
        scratch = ROOT / ".tmp"
        scratch.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            exe = Path(tmp) / "period-search.exe"
            subprocess.run(["g++", "-std=c++20", "-O3", str(SOLVER), "-o", str(exe)], check=True)
            replay(exe, rows)
    count = sum(int(row["nodes"]) for row in rows)
    action = "replayed" if args.solver or args.replay else "validated the stored rows for"
    print(f"Verified 1,190 modular cases and the period-35 receipt; {action} "
          f"{len(rows)} periods ({count:,} search nodes).")
