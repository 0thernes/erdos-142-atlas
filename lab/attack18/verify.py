"""Audit the finite records or repeat the actual enumerations. Python 3.9+."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
PAIRS = 20
BUDGET = 14

# One-based witness from M. Ergezer, Zenodo 20463334, N212_K43_witness.json.
ERGEZER = [
    3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,75,76,
    91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,
    202,204,205,207,211
]


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def free(a, n, k):
    s = set(a)
    require(len(a) == len(s) == k and min(s) >= 1 and max(s) <= n, "invalid size or domain")
    require(not any(2*y-x in s for x in s for y in s if x < y), "progression found")


def read(name):
    return (BASE / name).read_text(encoding="utf8")


def rows(txt, d):
    lines = txt.splitlines()
    require(lines[:2] == [f"max_deletions {d}",
            "left_del viable_masks forced_fit_33 right_completions tail_nodes"], "bad header")
    require(lines[-1] == "EXHAUSTED" and len(lines) == d+4, "unfinished run")
    table = [list(map(int, line.split())) for line in lines[2:-1]]
    for k, row in enumerate(table):
        require(len(row) == 5 and row[0] == k and min(row) >= 0, "bad row")
        require(row[1] <= math.comb(32,k), "impossible mask total")
    return table


def check_classes(text, table):
    lines = text.splitlines()
    require(len(lines) == 161 and lines[0] ==
            "keep_low5 left_del viable_masks forced_fit_33 right_completions tail_nodes",
            "incomplete partition table")
    totals = {k: [0]*4 for k in range(10, 15)}
    for i, line in enumerate(lines[1:]):
        mask, k, *row = map(int, line.split())
        require((mask, k) == (i // 5, 10 + i % 5) and len(row) == 4 and min(row) >= 0,
                "bad partition key or row")
        require(row[0] <= math.comb(27, k-5+bin(mask).count("1")), "too many masks")
        totals[k] = [x+y for x, y in zip(totals[k], row)]
    require(all(table[k][1:] == row for k, row in totals.items()), "partition totals")


def audit():
    free(ERGEZER, 212, 43)
    seed = [1 + int(format(i, "b"), 3) for i in range(64)]
    free(seed, 365, 64)
    require(all(x+y == 366 for x,y in zip(seed, reversed(seed))), "seed reflection")
    for c in (212, 213):
        r = json.loads(read(f"folded-{PAIRS}-{c}.json"))
        require((r["N"], r["axis"], r["pairs"], r["target"]) ==
                (212, c, PAIRS, 44), "wrong pair instance")
        require(not r["forceEndpoints"] and not r["reachesTarget"], "incomplete or positive instance")
        require(len(r["levels"]) == PAIRS+1 and sum(r["levels"]) == r["nodes"]
                and r["levels"][0] == 1 and r["levels"][-1] == r["cores"] > 0, "node mismatch")
        for field in ("shifts", "eligibleHistogram", "maxSizeHistogram"):
            require(sum(r[field].values()) == r["placements"], "placement mismatch")
        require(r["shifts"]["0"] == r["cores"], "missing central placements")
        maximum = max(map(int, r["maxSizeHistogram"]))
        require(maximum < 44, "44 has not been excluded")
        witness = r["witness"]
        free(witness, 212, maximum)
        require(maximum == 42 and all(c-x in witness for x in witness), "21-pair lower witness")
        require(any(sum(x < s-x and s-x in witness for x in witness) >= PAIRS
                    for s in range(c, 1, -2)), "witness lacks the reported core")
        print("sum", c, "cores", r["cores"], "placements", r["placements"], "maximum", maximum)
    for d in (9, 10, 11, 12, 13, BUDGET):
        table = rows(read(f"halves-{d}.txt"), d)
        if d in (12, 13, 14):
            header, sep, rust = read(f"halves-{d}-rust-replay.txt").partition("\n\n")
            require(sep and rust == read(f"halves-{d}.txt") and rows(rust, d) == table,
                    f"Rust table disagrees with C++ at total budget {d}")
            if d in (13, 14):
                require(header.splitlines()[-1] == "# SHA-256 of normalized stdout: "
                        + hashlib.sha256(rust.encode("utf8")).hexdigest(), "Rust digest")
                require([sum(col) for col in zip(*(r[1:] for r in table))] ==
                        {13: [669531547, 10928, 2438533, 100],
                         14: [1193710580, 32651, 11764783, 1380]}[d], f"depth-{d} state counts")
            if d == 14:
                check_classes(read("halves-14-classes.txt"), table)
        if d <= 10:
            check = json.loads(read(f"half-{d}.json"))
            require(check["budget"] == d and check["witnesses"] == 0 and
                    len(check["table"]) == d+1, "wrong second run")
            for k, r in enumerate(check["table"]):
                require((r["k"],r["masks"],r["rightMasks"]) ==
                        (k, math.comb(32,k), table[k][3]), "independent count mismatch")
        print("deletions", d, "right completions", sum(row[3] for row in table))
    print("Record consistency and witnesses passed. Use --full to rerun the enumerations.")


def run(*args):
    return subprocess.run(args, cwd=BASE, capture_output=True, encoding="utf8",
                          check=True).stdout


def replay(full):
    require(json.loads(run("node","folded.mjs","test")) ==
            {"passed": True, "checks": 381, "extensions": 98}, "folded self-test")
    require(run("lean", "-j1", "Attack18.lean") == read("lean-check.txt"), "Lean replay")
    require(run("lean", "-j1", "-DwarningAsError=true", "PrefixPacking.lean") ==
            read("prefix-check.txt"), "packing proof")
    import sys
    import partition
    print(run(sys.executable, "-B", "check_prefix.py"), end="")
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp).resolve() / ("halves.exe" if os.name == "nt" else "halves"))
        run(os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-march=native",
            "halves.cpp", "-o", exe)
        rust = str(Path(tmp).resolve() / ("cross.exe" if os.name == "nt" else "cross"))
        run(os.environ.get("RUSTC", "rustc"), "-O", "halves_rust.rs", "-o", rust)
        # Compare all 32 classes, their sum, and an invalid receipt.
        record_dir = Path(tmp) / "records"
        require(partition.replay((exe, rust), 8, record_dir) == read("halves-8.txt"),
                "prefix partition control")
        stale = record_dir / "0-8-7-8-0.json"
        saved = json.loads(stale.read_text(encoding="utf8"))
        saved["args"][-1] = 1
        stale.write_text(json.dumps(saved), encoding="utf8")
        try:
            partition.replay((exe, rust), 8, record_dir)
        except ValueError as err:
            if "stale record" not in str(err):
                raise
        else:
            raise ValueError("wrong prefix accepted")
        print("All 32 prefix classes agree. Wrong-class mutation rejected.")
        for d in ((9, 10, 11, 12, 13, BUDGET) if full else (8,)):
            txt = run(exe, str(d))
            require(txt == read(f"halves-{d}.txt"), "C++ replay")
            if d in (8, 12, 13, 14):
                require(run(rust, str(d)) == txt, f"Rust cross-check at total budget {d}")
            if d <= 10:
                j = json.loads(run("node","half_check.mjs",str(d)))
                require(j["witnesses"] == 0 and [r["rightMasks"] for r in j["table"]] ==
                        [row[3] for row in rows(txt,d)], "JavaScript cross-check")
                if d > 8:
                    require(j == json.loads(read(f"half-{d}.json")), "JavaScript replay")
    if full:
        for c in (212,213):
            j = json.loads(run("node","folded.mjs",str(PAIRS),str(c)))
            require(j == json.loads(read(f"folded-{PAIRS}-{c}.json")), "pair replay")
    print("Full replay passed." if full else "Small controls and Lean passed.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true")
    mode.add_argument("--full", action="store_true")
    options = p.parse_args()
    audit()
    if options.quick or options.full:
        replay(options.full)
