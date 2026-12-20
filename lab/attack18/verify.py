"""Audit the finite records or repeat the actual enumerations. Python 3.9+."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import partition

BASE = Path(__file__).resolve().parent
PAIRS = 20
BUDGET = 14
FILES = set("""
Attack18.lean Attack18.pdf Attack18.tex PrefixPacking.lean PrefixPacking.pdf PrefixPacking.tex
README.md check_prefix.py folded-20-212.json folded-20-213.json folded-test.json folded.mjs
half-10.json half-9.json half_check.mjs halves-14-classes.txt halves.cpp halves_rust.rs
lean-check.txt lean-toolchain partition.py prefix-check.txt verify.py
""".split())
FILES.update(f"halves-{d}.txt" for d in range(8, BUDGET+1))
FILES.update(f"halves-{d}-rust-replay.txt" for d in (12, 13, 14))
FILES.update("ternary_faces/" + f for f in """
README.md TernaryFaces.pdf TernaryFaces.tex TernaryObstruction.lean axioms.txt check_heavy.py
heavy.json heavy.py lean-toolchain replay.py
""".split())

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
    require(isinstance(a, list) and all(type(x) is int for x in a), "integer coordinates required")
    s = set(a)
    require(len(a) == len(s) == k and min(s) >= 1 and max(s) <= n, "invalid size or domain")
    require(not any(2*y-x in s for x in s for y in s if x < y), "progression found")


def read(name):
    return (BASE / name).read_text(encoding="utf8")


def manifest(text):
    seen = set()
    for line in text.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match, "malformed manifest entry")
        h, name = match.groups()
        require(name in FILES and name not in seen, f"unexpected or duplicate entry {name}")
        path = BASE / name
        require(path.resolve(strict=True) == path and partition.digest(path) == h, name)
        seen.add(name)
    require(seen == FILES, f"missing entries {sorted(FILES - seen)}")


def rows(txt, d):
    lines = txt.splitlines()
    require(lines[:2] == [f"max_deletions {d}",
            "left_del viable_masks forced_fit_33 right_completions tail_nodes"], "bad header")
    require(lines[-1] == "EXHAUSTED" and len(lines) == d+4, "unfinished run")
    table = [list(map(int, line.split())) for line in lines[2:-1]]
    for k, row in enumerate(table):
        require(len(row) == 5 and row[0] == k and min(row) >= 0, "bad row")
        partition.check_counts(row[1:], k, math.comb(32,k))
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
        partition.check_counts(row, k, math.comb(27, k-5+bin(mask).count("1")))
        totals[k] = [x+y for x, y in zip(totals[k], row)]
    require(all(table[k][1:] == row for k, row in totals.items()), "partition totals")


def count(x):
    return type(x) is int and x >= 0


def audit():
    manifest(read("SHA256SUMS"))
    sample = partition.decode(read("folded-test.json"))
    require(sample == {"passed": True, "checks": 381, "extensions": 98}
            and sample["passed"] is True, "folded test receipt")
    free(ERGEZER, 212, 43)
    seed = [1 + int(format(i, "b"), 3) for i in range(64)]
    free(seed, 365, 64)
    require(all(x+y == 366 for x,y in zip(seed, reversed(seed))), "seed reflection")
    for c in (212, 213):
        r = partition.decode(read(f"folded-{PAIRS}-{c}.json"))
        require((r["N"], r["axis"], r["pairs"], r["target"]) ==
                (212, c, PAIRS, 44), "wrong pair instance")
        require(r["forceEndpoints"] is False and r["reachesTarget"] is False,
                "incomplete or positive instance")
        require(isinstance(r["levels"], list) and all(map(count, r["levels"]))
                and all(count(r[name]) for name in ("nodes", "cores", "placements")), "bad count")
        require((r["cores"], r["placements"]) == {212: (15038, 30846), 213: (34527, 61101)}[c],
                "paper counts")
        require(len(r["levels"]) == PAIRS+1 and sum(r["levels"]) == r["nodes"]
                and r["levels"][0] == 1 and r["levels"][-1] == r["cores"] > 0, "node mismatch")
        for field in ("shifts", "eligibleHistogram", "maxSizeHistogram"):
            require(isinstance(r[field], dict) and all(
                re.fullmatch(r"0|[1-9][0-9]*", label) and count(value) and value > 0
                for label, value in r[field].items()), "invalid histogram")
            require(sum(r[field].values()) == r["placements"], "placement mismatch")
        require(set(r["maxSizeHistogram"]) == {"40", "41", "42"} and
                r["maxSizeHistogram"]["40"] == r["eligibleHistogram"]["0"],
                "core extension counts")
        require(r["shifts"]["0"] == r["cores"], "missing central placements")
        maximum = max(map(int, r["maxSizeHistogram"]))
        require(maximum < 44, "44 has not been excluded")
        witness = r["witness"]
        free(witness, 212, maximum)
        require(maximum == 42 and all(c-x in witness for x in witness), "21-pair lower witness")
        require(any(sum(x < s-x and s-x in witness for x in witness) >= PAIRS
                    for s in range(c, 1, -2)), "witness lacks the reported core")
        print("sum", c, "cores", r["cores"], "placements", r["placements"], "maximum", maximum)
    for d in range(8, BUDGET + 1):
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
        if d in (9, 10):
            check = partition.decode(read(f"half-{d}.json"))
            require(check["budget"] == d and count(check["witnesses"]) and check["witnesses"] == 0
                    and isinstance(check["table"], list) and len(check["table"]) == d+1,
                    "wrong second run")
            for k, r in enumerate(check["table"]):
                require(set(r) == {"k", "masks", "leftPrefixes", "rightMasks", "maxPool"}
                        and all(map(count, r.values())), "invalid second run counts")
                require((r["k"],r["masks"],r["rightMasks"]) ==
                        (k, math.comb(32,k), table[k][3]), "independent count mismatch")
        print("deletions", d, "right completions", sum(row[3] for row in table))
    print("Record consistency and witnesses passed. Use --full to rerun the enumerations.")


def run(*args):
    return subprocess.run(args, cwd=BASE, capture_output=True, encoding="utf8",
                          check=True).stdout


def replay(full):
    require("version 4.35.0," in run("lean", "--version"), "wrong Lean toolchain")
    require(partition.decode(run("node","folded.mjs","test")) ==
            {"passed": True, "checks": 381, "extensions": 98}, "folded self-test")
    require(run("lean", "-j1", "-DwarningAsError=true", "Attack18.lean") ==
            read("lean-check.txt"), "Lean replay")
    require(run("lean", "-j1", "-DwarningAsError=true", "PrefixPacking.lean") ==
            read("prefix-check.txt"), "packing proof")
    import sys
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
        saved = partition.decode(stale.read_text(encoding="utf8"))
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
                j = partition.decode(run("node","half_check.mjs",str(d)))
                require(j["witnesses"] == 0 and [r["rightMasks"] for r in j["table"]] ==
                        [row[3] for row in rows(txt,d)], "JavaScript cross-check")
                if d > 8:
                    require(j == partition.decode(read(f"half-{d}.json")), "JavaScript replay")
    if full:
        for c in (212,213):
            j = partition.decode(run("node","folded.mjs",str(PAIRS),str(c)))
            require(j == partition.decode(read(f"folded-{PAIRS}-{c}.json")), "pair replay")
    print("Full replay passed." if full else "Small controls and Lean passed.")


def test_rejections():
    """Exercise the real parsers. No study data is modified."""
    tests = 0
    def reject(reason, function, *args):
        nonlocal tests
        try:
            function(*args)
        except ValueError as err:
            require(reason in str(err), f"unexpected rejection {err}")
            tests += 1
        else:
            raise ValueError(f"accepted invalid receipt ({reason})")

    lines = read("SHA256SUMS").splitlines()
    reject(lines[0][66:], manifest, "0"*64 + lines[0][64:])
    reject("duplicate entry", manifest, "\n".join([lines[0], *lines]))
    reject("missing entries", manifest, "\n".join(lines[1:]))
    reject("malformed manifest", manifest, lines[0].replace("  ", " *", 1))
    reject("duplicate JSON", partition.decode, '{"a":{"passed":false,"passed":true}}')
    reject("non-integer", partition.decode, '{"witnesses":0.0}')
    reject("integer coordinates", free, [True, 2], 2, 2)
    table = read("halves-14.txt")
    reject("unfinished run", rows, table.replace("EXHAUSTED", "PARTIAL"), 14)
    reject("orphan counts", rows, table.replace("0 0 0 0 0\n", "0 0 1 0 0\n", 1), 14)
    reject("impossible mask count", rows, table.replace("0 0 0 0 0\n", "0 2 0 0 0\n", 1), 14)
    parts = read("halves-14-classes.txt").splitlines()
    reject("partition key", check_classes, "\n".join([parts[0], parts[2], *parts[2:]]), rows(table, 14))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "record.json"
        receipt = {"binary":"test", "args":[8, 7, 8, False], "stdout":""}
        path.write_text(json.dumps(receipt), encoding="utf8")
        reject("stale record", partition.run_one, None, [8, 7, 8, 0], path, "test")
    print(f"PASS rejected {tests} invalid inputs")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true")
    mode.add_argument("--full", action="store_true")
    mode.add_argument("--test", action="store_true", help="run receipt rejection tests")
    options = p.parse_args()
    audit()
    if options.test:
        test_rejections()
    if options.quick or options.full:
        replay(options.full)
