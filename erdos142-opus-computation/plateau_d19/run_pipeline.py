"""Driver for the D = 19 plateau certificate: build, generate, compress, check, negative tests.

AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, PL plateau certifier), 2026-11-30 PT.

Usage (from any directory):
    py -3.12 -I run_pipeline.py --run run1 --scratch <scratch directory>

Large raw files (the 114 MB sorted window list, raw h) and the compiled generator go to
<scratch>/<run>/; only small deterministic outputs and the gzip certificate go to
out/<run>/ next to this script.  Outputs name files by relative names only.
"""

import argparse
import gzip
import hashlib
import json
import platform
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent                      # project root
BFILE = HERE.parent / "cross_model_audit" / "oeis_downloads" / "b051013.txt"
NEON_JSONL = ROOT / "neon4-dossier" / "lab" / "results" / "beta_exact_rust.jsonl"
CANTOR27 = "".join("1" if i in (0, 1, 3, 4, 9, 10, 12, 13) else "0" for i in range(27))

MAIN = (19, 8, 27)
SANITY = [(12, 56, 177), (13, 6, 19)]
NEG_GEN = [(19, 29, 98, 1000), (18, 8, 27, 1000)]


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(cmd, timings, label, expect=(0,)):
    t = time.perf_counter()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    timings[label] = round(time.perf_counter() - t, 2)
    if proc.returncode not in expect:
        sys.stderr.write(proc.stdout + proc.stderr)
        raise SystemExit(f"{label}: exit {proc.returncode}, expected {expect}")
    return proc


def neon_word():
    raw = NEON_JSONL.read_bytes().replace(b"\r\n", b"\n")
    rows = [line for line in raw.split(b"\n") if line.strip()]
    (row,) = [r for r in rows if json.loads(r)["k"] == 3 and json.loads(r)["D"] == 19]
    rec = json.loads(row)
    return rec, hashlib.sha256(raw).hexdigest(), hashlib.sha256(row + b"\n").hexdigest()


def gzip_det(src, dst):
    with open(src, "rb") as fin, open(dst, "wb") as fout:
        with gzip.GzipFile(filename="", mode="wb", fileobj=fout, compresslevel=9, mtime=0) as gz:
            shutil.copyfileobj(fin, gz, 1 << 20)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", required=True)
    ap.add_argument("--scratch", required=True)
    args = ap.parse_args()
    out = HERE / "out" / args.run
    raw = Path(args.scratch) / args.run
    out.mkdir(parents=True, exist_ok=True)
    raw.mkdir(parents=True, exist_ok=True)
    timings, summary = {}, {"run": args.run}

    gcc = subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    summary["environment"] = {"python": sys.version.split()[0], "gcc": gcc,
                              "platform": platform.platform(), "machine": platform.machine()}
    summary["inputs"] = {
        "plateau_gen.c": sha(HERE / "plateau_gen.c"),
        "plateau_check.py": sha(HERE / "plateau_check.py"),
        "run_pipeline.py": sha(HERE / "run_pipeline.py"),
        "b051013.txt": sha(BFILE),
    }
    rec, jsonl_lf_sha, row_sha = neon_word()
    summary["neon_record"] = {"jsonl_sha256_lf": jsonl_lf_sha, "row_sha256_lf": row_sha,
                              "word": rec["word"], "vertices": rec["vertices"], "edges": rec["edges"],
                              "density": rec["density"], "prefix_excess_h0": rec["prefix_excess_h0"],
                              "max_potential": rec["max_potential"]}

    exe = raw / "plateau_gen.exe"
    run(["gcc", "-O2", "-std=c11", "-Wall", "-Wextra", "-o", str(exe), str(HERE / "plateau_gen.c")],
        timings, "compile")
    summary["generator_exe_sha256"] = sha(exe)
    checker = [sys.executable, "-I", str(HERE / "plateau_check.py")]

    results = {}
    for (D, p, q) in [MAIN] + SANITY:
        tag = f"D{D}_p{p}_q{q}"
        prefix = raw / tag
        run([str(exe), str(D), str(p), str(q), str(prefix)], timings, f"gen_{tag}")
        gen = json.loads((raw / f"{tag}.summary.json").read_text(encoding="utf-8"))
        shutil.copyfile(raw / f"{tag}.summary.json", out / f"gen_{tag}.json")
        dtype = gen["h_dtype"]
        h_raw = raw / f"{tag}.h.{dtype}"
        cert = out / f"h_{tag}.{dtype}.gz"
        gzip_det(h_raw, cert)
        states_sha = sha(raw / f"{tag}.states.u64le")
        entry = {"generator": gen, "states_u64le_sha256": states_sha, "h_raw_sha256": sha(h_raw),
                 "certificate_file": cert.name, "certificate_sha256": sha(cert),
                 "certificate_bytes": cert.stat().st_size}
        cmd = checker + ["cert", "--D", str(D), "--p", str(p), "--q", str(q), "--h", str(cert),
                         "--dtype", dtype, "--bfile", str(BFILE), "--states-sha256", states_sha,
                         "--out", str(out / f"check_{tag}.json")]
        if (D, p, q) == MAIN:
            cmd += ["--witness", rec["word"], CANTOR27, "--perturb-test"]
        run(cmd, timings, f"check_{tag}")
        chk = json.loads((out / f"check_{tag}.json").read_text(encoding="utf-8"))
        entry["checker_all_checks_pass"] = chk["all_checks_pass"]
        results[tag] = entry

    run(checker + ["words", "--word", rec["word"], CANTOR27, "--maxstep", "26", "--structure",
                   "--out", str(out / "words_maxstep26.json")], timings, "words")
    words = json.loads((out / "words_maxstep26.json").read_text(encoding="utf-8"))
    results["words_maxstep26"] = {"all_checks_pass": words["all_checks_pass"]}

    for (D, p, q, cap) in NEG_GEN:
        tag = f"D{D}_p{p}_q{q}_cap{cap}"
        prefix = raw / tag
        run([str(exe), str(D), str(p), str(q), str(prefix), str(cap)], timings, f"gen_{tag}", expect=(3,))
        gen = json.loads((raw / f"{tag}.summary.json").read_text(encoding="utf-8"))
        shutil.copyfile(raw / f"{tag}.summary.json", out / f"gen_{tag}.json")
        entry = {"generator": gen}
        if isinstance(gen["positive_cycle"], dict):
            shutil.copyfile(raw / f"{tag}.cycle.txt", out / f"cycle_{tag}.txt")
            run(checker + ["cycle", "--word-file", str(out / f"cycle_{tag}.txt"), "--D", str(D),
                           "--p", str(p), "--q", str(q), "--out", str(out / f"cycle_check_{tag}.json")],
                timings, f"cycle_{tag}")
            cyc = json.loads((out / f"cycle_check_{tag}.json").read_text(encoding="utf-8"))
            entry["cycle_refutes_claimed_bound"] = cyc["refutes_claimed_bound"]
        results[tag] = entry

    summary["results"] = results
    (out / "pipeline_summary.json").write_text(json.dumps(summary, indent=1, sort_keys=True) + "\n",
                                               encoding="utf-8", newline="\n")
    (out / "timings_seconds.json").write_text(json.dumps(timings, indent=1, sort_keys=True) + "\n",
                                              encoding="utf-8", newline="\n")
    print(json.dumps({"run": args.run, "timings": timings}, indent=1))


if __name__ == "__main__":
    main()
