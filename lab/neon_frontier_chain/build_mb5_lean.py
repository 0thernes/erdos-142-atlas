#!/usr/bin/env python3
"""Patch MakerBreaker5APShard0..7.lean & MakerBreaker5APFinal.lean to use checkNodeList_append,
then compile Core -> Table -> 8 parallel Shards -> Final and check axioms!"""
import concurrent.futures
import os
import re
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
LAKE = Path.home() / ".elan" / "bin" / "lake.exe"
BUILD_LIB = LEAN_DIR / ".lake" / "build" / "lib" / "lean"


def fold_append_proof(names):
    # Right-associated `a ++ (b ++ c)` matches Lean's `a ++ b ++ c`!
    # Wait: in Lean 4, `++` is RIGHT-associative (`infixr:65 " ++ " => HAppend.hAppend`)!
    if len(names) == 1:
        return names[0]
    return f"(checkNodeList_append {names[0]} {fold_append_proof(names[1:])})"


def patch_shards_and_final():
    for k in range(8):
        p = LEAN_DIR / f"MakerBreaker5APShard{k}.lean"
        txt = p.read_text(encoding="utf-8")
        cnames = re.findall(rf"def (s{k}_c\d+) : List Node5", txt)
        assert cnames, f"No chunks in {p}"
        proof_expr = fold_append_proof([f"{c}_valid" for c in cnames])
        idx = txt.index(f"theorem shard{k}_valid")
        new_tail = (
            f"theorem shard{k}_valid : checkNodeList mbTree5 shard{k} = true :=\n"
            f"  {proof_expr}\n\n"
            f"end MakerBreaker5AP\n"
        )
        p.write_text(txt[:idx] + new_tail, encoding="utf-8")

    fp = LEAN_DIR / "MakerBreaker5APFinal.lean"
    ftxt = fp.read_text(encoding="utf-8")
    all_proof = fold_append_proof([f"shard{k}_valid" for k in range(8)])
    new_block = (
        f"theorem allNodes5_valid_list : checkNodeList mbTree5 allNodes5 = true :=\n"
        f"  {all_proof}\n\n"
        f"theorem allNodes5_valid : ∀ nd ∈ allNodes5, checkNode mbTree5 nd = true :=\n"
        f"  checkNodeList_mem allNodes5_valid_list\n"
    )
    ftxt = re.sub(
        r"theorem allNodes5_valid :.*?theorem allNodes5_matches_tree",
        new_block + "\ntheorem allNodes5_matches_tree",
        ftxt,
        flags=re.S,
    )
    fp.write_text(ftxt, encoding="utf-8")
    print("Patched all 8 shards + MakerBreaker5APFinal.lean cleanly!")


def compile_mod(name: str):
    t0 = time.time()
    out_olean = BUILD_LIB / f"{name}.olean"
    res = subprocess.run(
        [str(LAKE), "env", "lean", f"{name}.lean", "-o", str(out_olean)],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    return name, res.returncode, dt, res.stdout + res.stderr


def main():
    patch_shards_and_final()
    for base in ["MakerBreaker5AP", "MakerBreaker5APTable"]:
        if (BUILD_LIB / f"{base}.olean").exists():
            print(f"[{base}] cached olean OK", flush=True)
            continue
        name, rc, dt, out = compile_mod(base)
        print(f"[{name}] rc={rc} ({dt:.2f}s)", flush=True)
        if out.strip():
            print(out.strip(), flush=True)
        if rc != 0:
            raise SystemExit(rc)

    # Compile all 8 shards in parallel (4 workers at a time for gentle RAM usage!)
    t_par = time.time()
    todo = [f"MakerBreaker5APShard{k}" for k in range(8) if not (BUILD_LIB / f"MakerBreaker5APShard{k}.olean").exists()]
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(compile_mod, m) for m in todo]
        for f in concurrent.futures.as_completed(futs):
            name, rc, dt, out = f.result()
            print(f"[{name}] rc={rc} ({dt:.2f}s)", flush=True)
            if out.strip():
                print(out.strip(), flush=True)
            if rc != 0:
                raise SystemExit(rc)
    print(f"ALL 8 SHARDS COMPILED IN {time.time() - t_par:.2f}s WALL TIME!", flush=True)

    # Compile Final!
    name, rc, dt, out = compile_mod("MakerBreaker5APFinal")
    print(f"[{name}] rc={rc} ({dt:.2f}s)", flush=True)
    if out.strip():
        print(out.strip(), flush=True)
    if rc != 0:
        raise SystemExit(rc)

    # Axiom audit!
    audit = subprocess.run(
        [
            str(LAKE),
            "env",
            "lean",
            "--stdin",
        ],
        input=(
            "import MakerBreaker5APFinal\n"
            "#print axioms MakerBreaker5AP.maker_wins_5ap_28_mf\n"
            "#print axioms MakerBreaker5AP.maker_wins_5ap_ge_28\n"
            "#print axioms MakerBreaker5AP.tamper_empty_branch_rejected\n"
            "#print axioms MakerBreaker5AP.tamper_bogus_fork_rejected\n"
        ),
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
    )
    print("=== AXIOM AUDIT ===", flush=True)
    print(audit.stdout + audit.stderr, flush=True)
    if audit.returncode != 0:
        raise SystemExit(audit.returncode)


if __name__ == "__main__":
    main()
