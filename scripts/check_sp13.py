"""Check the archived SP-13(c) study without writing into the checkout.

The default checks the dated receipts and independently reruns finite enumeration.
Use --lean for fresh Lean checks, --extended for the complete checker suite,
and --paper for a fresh offline Tectonic comparison with the published pages.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

STUDY = Path(__file__).resolve().parents[1] / "lab" / "state_complexity"
FILES = {"Probe.lean", "Probe.pdf", "Probe.tex", "README.md", "check.py",
         "finite.json", "lean-toolchain", "verification.json", "verify.py"}
PIN = "leanprover/lean4:v4.35.0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["Probe." + name for name in (
    "sharp", "distinguish", "suffix", "recover", "separate", "Count.normalize",
    "Count.decode_lang", "Count.unbounded", "Count.state_count", "Count.recognition",
    "Count.antichain")]
CONTROLS = ["Narrow", "TooFew", "AllTails"]


def require(condition, what):
    if not condition:
        raise ValueError(what)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def snapshot(folder):
    """Pin a complete, flat manifest. A missing row is itself a failed check."""
    paths = FILES | {"SHA256SUMS"}
    files = {}
    for name in sorted(paths):
        p = folder / name
        require(not p.is_symlink() and p.is_file(), f"Missing or linked file: {name}")
        files[name] = p.read_bytes()
    seen = set()
    for row in files["SHA256SUMS"].decode("ascii").splitlines():
        checksum, sep, name = row.partition("  ")
        require(sep and name in FILES and name not in seen, f"Invalid manifest row: {row}")
        require(sha(files[name]) == checksum, f"Hash mismatch: {name}")
        seen.add(name)
    require(seen == FILES, f"Missing manifest rows: {sorted(FILES - seen)}")
    require(files["lean-toolchain"].decode().strip() == PIN, "Unexpected Lean toolchain")
    # Archive at a49224ae. A changed study needs an explicit review of its new manifest.
    require(sha(files["SHA256SUMS"]) == "9df42c4ea2d66616a9aec0a4f794ce0ed4255091cc161867cc0c99a8265db7c9",
            "SP-13 manifest differs from the reviewed edition")
    return files


def check_axioms(output):
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    require(len(rows) == len(TARGETS) and {n for n, _ in rows} == set(TARGETS),
            "Incomplete or duplicate axiom reports")
    for name, axioms in rows:
        require(set(axioms.split(", ")) <= AXIOMS, f"Unexpected axiom for {name}")


def check_counts(data):
    expected = {(k, d) for k in range(3, 10) for d in range(1, 16 // (k - 1) + 1)}
    rows = data["automata"]
    require(len(rows) == len(expected) and {(r["k"], r["D"]) for r in rows} == expected,
            "Wrong parameter grid")
    require(set(data["controls"]) == set(CONTROLS), "Missing finite witness")
    for row in rows:
        k, d = row["k"], row["D"]
        w = (k - 1) * d
        m = 1 + (k - 2) * d // (k - 1)
        lo, residual, live, raw = (row[f] for f in ("lower", "residuals", "live_masks", "raw"))
        require(m == row["width"] and 1 <= lo <= residual <= live <= raw
                <= lo ** ((w + m - 1) // m) <= residual ** (k + 1),
                f"State bound failed for k={k}, D={d}")
        if (k, d) == (4, 5):
            require((raw, live, residual) == (12903, 1127, 762), "Paper example mismatch")
    require(data["probes"] == {"tested": 38802, "false_positives_beyond_threshold": 402},
            "Paper probe counts disagree")


def check_table(tex, data):
    """Compare all six printed rows with the enumeration, including the live mask column."""
    fields = ("k", "D", "lower", "residuals", "live_masks", "raw")
    rows = {(r["k"], r["D"]): tuple(r[f] for f in fields) for r in data["automata"]}
    keys = [(3, 2), (3, 8), (4, 5), (5, 4), (6, 3), (9, 2)]
    start = r"k&D&I_k(m)&M&L&I_k(W)\\ \hline"
    require(tex.count(start) == 1, "Missing or repeated table header")
    table = tex.split(start)[1].split(r"\end{array}")[0].strip()
    actual = [tuple(int(x) for x in line.split("&")) for line in table.split(r"\\")]
    require(actual == [rows[key] for key in keys], "Printed state table differs")


def check_receipt(data, source):
    require(data["source_sha256"] == sha(source), "Receipt belongs to a different proof")
    requested = re.findall(r"^#print axioms (\S+)$", source.decode(), re.M)
    require(requested == data["targets"] == TARGETS, "Target list changed")
    checks = data["checks"]
    tools = ["lean", "lean", "leanchecker", "leanchecker-paranoid", "leanexport",
             "con-leche", "con-ron", "nanoda_bin"] + ["lean"] * len(CONTROLS)
    require([c["tool"] for c in checks] == tools, "Missing, reordered or extra checks")
    for index, row in enumerate(checks):
        negative = index >= 8
        require(row["negative"] is negative and row["exit"] == int(negative),
                f"Wrong exit for {row['tool']}")
        require(re.fullmatch("[0-9a-f]{64}", row["sha256"]), "Bad tool hash")
    require("version 4.35.0," in checks[0]["text"], "Wrong Lean version")
    require(len({r["sha256"] for r in checks if r["tool"] == "lean"}) == 1,
            "Multiple Lean executables in one receipt")
    check_axioms(checks[1]["text"])
    for report in checks[5:7]:
        require(re.search(r"\baccepted 1704 declarations\b", report["text"]),
                "Export acceptance count changed")
    nanoda = checks[7]["text"]
    require(nanoda.endswith("Checked 1872 declarations with no errors"), "Nanoda count changed")
    require(set(re.findall(r"^axiom ([\w.]+?)(?= |\.\{)", nanoda, re.M)) == AXIOMS,
            "Unexpected exported axiom")
    mutations = [
        ("Reads n D w ↔ w ≤ n*(D-w)", "Reads n D w ↔ w < n*(D-w)"),
        ("I n D ((n+1)*D) ≤ M n D hd ^ (n+3)", "I n D ((n+1)*D) ≤ M n D hd ^ 1"),
        ("∀ G, Minimal n D w S G ↔ Minimal n D w T G", "∀ G, Tail n D w S G ↔ Tail n D w T G"),
    ]
    for name, row, (old, new) in zip(CONTROLS, checks[8:], mutations, strict=True):
        require(source.count(old.encode()) == 1 and name == row["control"], "Control identity")
        variant = source.replace(old.encode(), new.encode()).split(b"#print axioms")[0]
        require(sha(variant) == row["variant_sha256"], f"Wrong variant for {name}")
        errors = [line for line in row["text"].splitlines() if "error:" in line]
        require(errors and all(line.startswith(name + ".lean:") and
                               "type mismatch" in line.lower() for line in errors),
                f"{name} must fail with a type mismatch")
    require(data["export_bytes"] > 1000 and re.fullmatch("[0-9a-f]{64}", data["export_sha256"]),
            "Invalid export metadata")


def run(folder, *args):
    result = subprocess.run(args, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=3600)
    text = result.stdout.decode("utf8", "replace").replace("\r\n", "\n")
    if result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{text[-3000:]}")
    return text


def paper(folder, original):
    import pymupdf

    def read_pages(pdf):
        with pymupdf.open(stream=pdf, filetype="pdf") as doc:
            return [(page.get_text(), sorted(link["uri"] for link in page.get_links()
                                             if "uri" in link)) for page in doc]

    run(folder, "tectonic", "--only-cached", "--keep-logs", "Probe.tex")
    log = (folder / "Probe.log").read_text("utf8", errors="replace")
    for problem in ("undefined references", "undefined citations", "Missing character:",
                    "Overfull \\hbox", "Overfull \\vbox"):
        require(problem not in log, "TeX diagnostic: " + problem)
    pages = read_pages(original)
    require(len(pages) == 3 and all(text.strip() for text, _ in pages), "Missing paper pages")
    require(pages == read_pages((folder / "Probe.pdf").read_bytes()), "PDF text or links differ")
    print("Fresh TeX build matches the text and external links on all three archived pages")


def compile_proof(work, version):
    # Elan reads the temporary pin. The archived file remains untouched.
    toolchain = work / "lean-toolchain"
    if version != "4.35.0":
        toolchain.write_bytes(f"leanprover/lean4:v{version}\n".encode("ascii"))
    require(f"version {version}," in run(work, "lean", "--version"), "Wrong Lean version")
    output = run(work, "lean", "-j1", "-DwarningAsError=true", "Probe.lean")
    check_axioms(output)
    print(f"Lean {version} compiled the proof and reported all 11 axiom lists")


def replay(folder, *, lean=False, extended=False, typeset=False, compat=None):
    files = snapshot(folder)
    proof = files["Probe.lean"]
    record = json.loads(files["verification.json"])
    check_receipt(record, proof)
    counts = json.loads(files["finite.json"])
    check_counts(counts)
    check_table(files["Probe.tex"].decode(), counts)
    print("Dated evidence validated against the proof and manifest", flush=True)
    with tempfile.TemporaryDirectory(prefix="sp13-") as scratch:
        work = Path(scratch)
        # Never copy the expected outputs into the directory where they are regenerated.
        for name in ("Probe.lean", "lean-toolchain", "check.py", "verify.py", "Probe.tex"):
            (work / name).write_bytes(files[name])
        run(work, sys.executable, "-I", "-X", "utf8", "-B", "check.py")
        require((work / "finite.json").read_bytes() == files["finite.json"],
                "Fresh enumeration differs from finite.json")
        print("Reproduced all 26 rows, 38,802 probes and three witnesses", flush=True)
        if extended:
            run(work, sys.executable, "-I", "-X", "utf8", "-B", "verify.py")
            fresh = json.loads((work / "verification.json").read_bytes())
            check_receipt(fresh, proof)
            for key in ("export_sha256", "export_bytes"):
                require(fresh[key] == record[key], f"Different export field: {key}")
            print("Six checks and three negative controls passed. Export SHA-256:",
                  fresh["export_sha256"], flush=True)
        elif lean or compat:
            compile_proof(work, compat or "4.35.0")
        if typeset:
            paper(work, files["Probe.pdf"])
    require(snapshot(folder) == files, "Study changed during the replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="compile using the pinned Lean version")
    mode.add_argument("--extended", action="store_true", help="repeat the full six-checker audit")
    mode.add_argument("--compat", choices=("4.36.0", "4.37.0", "4.37.1"),
                      help="test another Lean compiler on a temporary copy")
    parser.add_argument("--paper", action="store_true", help="compare rebuilt PDF using PyMuPDF")
    args = parser.parse_args()
    replay(STUDY, lean=args.lean, extended=args.extended, typeset=args.paper, compat=args.compat)
