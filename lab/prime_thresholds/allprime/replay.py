# SPDX-License-Identifier: Apache-2.0
"""Serial Lean source replay for the prime-length mixed thresholds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


HERE = Path(__file__).resolve().parent
ATLAS = HERE.parents[2]
MRST_REV = "bc1decf57c303804575d6f3299f13d32f3135555"
ATLAS_REV = "ffd3fb677f8b5767dbc4d68e6c9b45543b4ea30b"
LEAN = ["lean", "+leanprover/lean4:v4.35.0"]
PRIMES = (13, 17, 19, 23)
MRST_FILES = ["MRST/" + n for n in (
    "Core", "RunRigidity", "DivisorObstruction", "MainTheorem",
    "SmallPrimesCore", "SmallPrimesCert5", "SmallPrimesCert7", "SmallPrimes")]
ELEVEN = ["Words11", "Mask11", *(f"MaskRow{i}" for i in range(10, -1, -1)),
          "Final11", "Exact11"]
MIDDLE = ["WordTrie", "Packed", "Bridge", "Fast", "Universal", "Coloring",
          *(f"Check{p}" for p in PRIMES), "AllPrime"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(repo, rev, name):
    # Read committed bytes even if the checkout has advanced or contains edits.
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), "cat-file", "blob", f"{rev}:{name}"])


def sources(mrst, atlas):
    return {
        **{n: git_blob(mrst, MRST_REV, n + ".lean") for n in MRST_FILES},
        **{n: git_blob(atlas, ATLAS_REV, f"lab/prime_thresholds/kernel11/{n}.lean")
           for n in ELEVEN},
        **{n: (HERE / (n + ".lean")).read_bytes() for n in MIDDLE},
    }


def expected(name):
    """Require the precise theorem names and axiom sets, including native evaluations."""
    base = {"propext", "Classical.choice", "Quot.sound"}
    reduced = base - {"Classical.choice"}
    native = {p: f"tested{p}._native.native_decide.ax_1_1" for p in PRIMES}
    if name in MRST_FILES:
        return {}
    if name == "AllPrime":
        return {
            "MRST.Eleven.upper": base,
            **{f"MRST.Middle.upper{p}": base | {native[p]} for p in PRIMES},
            **{"MRST.Middle." + key: base | set(native.values())
               for key in ("allPrimeUpper", "mixedThreshold", "exactSizes")},
        }
    if name.startswith("Check"):
        p = int(name[5:])
        return {f"MRST.Middle.tested{p}": reduced | {native[p]}}
    titles = {
        "Words11": "four complete", "Mask11": "proofOfReject",
        **{f"MaskRow{i}": f"row{i}" for i in range(11)},
        "Final11": "patterns upper threshold", "Exact11": "exactSizes",
        "WordTrie": "complete", "Packed": "proofOfReject", "Bridge": "upper threshold",
        "Fast": "fastAll_correct", "Universal": "universalUpper universalThreshold universalSizes",
        "Coloring": "mixedEleven coloring_iff mixedOfBounds",
    }
    prefix = "MRST.Eleven." if name in ELEVEN else "MRST.Middle."
    return {prefix + title: reduced if name == "Fast" else base for title in titles[name].split()}


def check_reports(name, body):
    matches = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", body)
    reports = {key: [item.strip() for item in deps.split(",")] for key, deps in matches}
    if (len(matches) != len(reports) or "warning:" in body or "error:" in body
            or {key: set(items) for key, items in reports.items()} != expected(name)):
        raise SystemExit(f"Unexpected Lean diagnostics or axiom list in {name}.log\n{body[:2000]}")
    return reports


def write_json(path, data):
    staging = path.with_suffix(".tmp")
    staging.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    staging.replace(path)


def artifacts(run, name):
    return {name + ext: digest((run / (name + ext)).read_bytes())
            for ext in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".log")
            if (run / (name + ext)).is_file()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mrst", type=Path, required=True, help="MRST Git repository")
    parser.add_argument("--atlas", type=Path, default=ATLAS, help="Atlas Git repository")
    parser.add_argument("--resume", help="Name of an interrupted local replay directory")
    parser.add_argument("--out", type=Path, default=Path.cwd() / "build", help="Parent of replay directories")
    parser.add_argument("--inputs-only", action="store_true", help="Check all source pins and the archived axiom list")
    args = parser.parse_args()
    evidence = args.out.resolve()
    data = sources(args.mrst, args.atlas)
    expected_hashes = json.loads((HERE / "sources.json").read_text("utf-8"))
    if {n + ".lean": digest(blob) for n, blob in data.items()} != expected_hashes:
        raise SystemExit("Source mismatch. Preserve Git line endings and use the designated revisions.")
    check_reports("AllPrime", (HERE / "axioms.txt").read_text("utf-8"))
    if args.inputs_only:
        print("PASS: 34 source digests and the archived axiom list (no compilation)")
        return
    if args.resume:
        if not re.fullmatch(r"replay-\d{8}-\d{6}-\d+", args.resume):
            parser.error("Supply only the replay directory name")
        run = evidence / args.resume
    else:
        run = evidence / (time.strftime("replay-%Y%m%d-%H%M%S-") + str(os.getpid()))
        (run / "MRST").mkdir(parents=True)
    print(run, flush=True)
    env = dict(os.environ, LEAN_PATH=str(run), LEAN_NUM_THREADS="1")
    version = subprocess.check_output(LEAN + ["--version"], cwd=run, env=env).decode().strip()
    if not version.startswith("Lean (version 4.35.0,"):
        raise SystemExit(f"Unexpected Lean version {version}")
    inputs = {"lean": version, "mrst": MRST_REV, "atlas": ATLAS_REV,
              "script_sha256": digest(Path(__file__).read_bytes()),
              "sources_sha256": {n + ".lean": digest(b) for n, b in data.items()}}
    manifest = run / "inputs.json"
    progress = run / "progress.json"
    if args.resume:
        if (run / "verified.json").exists():
            parser.error("This replay already succeeded. Omit --resume for a fresh build.")
        if json.loads(manifest.read_text("utf-8")) != inputs:
            parser.error("Replay inputs changed. Omit --resume for a fresh build.")
        records = json.loads(progress.read_text("utf-8"))
        if list(records) != list(data)[:len(records)]:
            parser.error("Unexpected checkpoint order")
    else:
        for name, src in data.items():
            (run / (name + ".lean")).write_bytes(src)
        write_json(manifest, inputs)
        records = {}
        write_json(progress, records)

    for name, source in data.items():
        if (run / (name + ".lean")).read_bytes() != source:
            raise SystemExit(f"Input changed in {run} for {name}")
        log = run / (name + ".log")
        if name in records:
            if records[name]["sha256"] != artifacts(run, name):
                raise SystemExit(f"Checkpoint mismatch for {name}")
            check_reports(name, log.read_text("utf-8"))
            print("REUSED", name, flush=True)
            continue
        cmd = LEAN + ["-j1", "-M1800", "-DwarningAsError=true"]
        if name in MRST_FILES:
            cmd.append("-DautoImplicit=false")
        cmd.extend(["-o", name + ".olean", name + ".lean"])
        print("START", name, flush=True)
        start = time.monotonic()
        with log.open("wb") as h:
            result = subprocess.run(cmd, cwd=run, env=env, stdout=h, stderr=subprocess.STDOUT)
        elapsed = round(time.monotonic() - start, 3)
        body = log.read_text("utf-8")
        if result.returncode or not (run / (name + ".olean")).is_file():
            raise SystemExit(f"Lean failed ({result.returncode}) at {log}\n{body[:2000]}")
        reports = check_reports(name, body)
        records[name] = {"command": cmd, "seconds": elapsed, "axioms": reports,
                         "sha256": artifacts(run, name)}
        write_json(progress, records)
        print("PASS", name, elapsed, flush=True)
    for name, source in data.items():
        if ((run / (name + ".lean")).read_bytes() != source
                or artifacts(run, name) != records[name]["sha256"]
                or (name in MIDDLE and (HERE / (name + ".lean")).read_bytes() != source)):
            raise SystemExit(f"Run inputs or outputs changed for {name}")
    write_json(run / "verified.json", {"inputs": inputs, "modules": records})
    print((run / "AllPrime.log").read_text("utf-8"), flush=True)
    print("Verified", len(records), "modules. Receipt", run / "verified.json", flush=True)


if __name__ == "__main__":
    main()
