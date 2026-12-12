"""Offline arithmetic replay. With --atlas, also check original tail receipts."""
import argparse
import csv
import hashlib
import json
import tempfile
from pathlib import Path

from build_rows import FOOTER, HEADER, render
from check_rows import audit, check_replay, require

ROOT = Path(__file__).resolve().parent
TAILS = {
    84: (24, 110811, 416, 1, 62245),
    104: (28, 76618, 268, 1, -4794),
    114: (30, 112848, 360, 1, 16752),
    122: (32, 43999, 320, 1, 58401),
}


def load_rows():
    source = (ROOT / "Rows.lean").read_text(encoding="utf-8")
    rows = json.loads("[" + source[len(HEADER):-len(FOOTER)] + "]")
    require(len(rows) == 81 and render(rows) == source, "row encoding")
    for n, row in enumerate(rows):
        require(row and row[0] == 1 and len(row) <= n+1, ("support", n))
        require(all(type(x) is int and x > 0 for x in row), ("entry", n))
    return rows


def receipts(atlas, rows):
    base = atlas / "lab/v022_unified_chain/receipts"
    csv70 = atlas / "neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv"
    for file, targets in [
        (csv70, [*range(70, 81), 84]),
        (base / "q9_cpp_rtl_dual_104_122_receipt.txt", [104, 114, 122]),
        (base / "q9_zig_ltr_104_122_receipt.txt", [104, 114, 122]),
    ]:
        found = set()
        for fields in csv.reader(file.read_text(encoding="utf-8-sig").splitlines()):
            if not fields or not fields[0].isdigit() or int(fields[0]) not in targets:
                continue
            n, r, a, b, c = map(int, fields[:5])
            expected = ((len(rows[n])-1, *rows[n][-3:]) if n <= 80
                        else TAILS[n][:4])
            require((r, a, b, c) == expected, (file.name, n))
            found.add(n)
        require(found == set(targets), (file.name, "missing rows"))
        print(file.name, sorted(found))


def verify(atlas=None, replay=None):
    rows = load_rows()
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        csv_path = Path(work) / "summary.csv"
        audit(rows, csv_path)
        require(csv_path.read_bytes() == (ROOT / "summary.csv").read_bytes(), "summary")
    if replay:
        check_replay(replay, rows)
    if atlas:
        receipts(atlas, rows)
    for n, (_, a, b, c, gap) in TAILS.items():
        require(b*b-a*c == gap, ("tail", n))
    for n, minimum in [(74, 73559), (104, 69760)]:
        r, a, b, c = (22, *rows[74][-3:]) if n == 74 else TAILS[n][:4]
        require(c == 1 and a-r*(r-1)//2-(r-1)*(b-r) == minimum, ("maximal", n))
    print("summary.csv SHA-256", hashlib.sha256((ROOT / "summary.csv").read_bytes()).hexdigest())
    print("Finite checks passed. Counting and paper hypotheses require separate evidence.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", type=Path, help="Atlas root containing the cited receipts")
    parser.add_argument("--replay", type=Path, help="output of rows 64")
    args = parser.parse_args()
    verify(args.atlas, args.replay)
