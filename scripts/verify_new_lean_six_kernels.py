#!/usr/bin/env python3
"""5-Independent-Kernel / 6-Run Lean 4.35.0 Nuclear Audit for Our Brand-New Formal Proofs:
  1. SheraliAdamsHierarchyBarrier (Q7 all-level SA_t barrier, Q6 TI dual W=36 1137/2423, Z_7=6/13)
  2. MakerBreaker4AP              (Q14 Erdos-Selfridge 1973 potential theorem + all-N 4-AP thresholds 13/17)
  3. CutoffFrontierExt            (k=6 D=7 period-123 28/41 & D=8 minimal-period-412 277/412 + coprimality theorem)

Supports `--phase <fast|mb4_lc|mb4_lcp|mb4_ext|finalize>` (or no flags to run all sequentially)
persisting per-step verified receipts into `lab/sa_hierarchy/six_kernel_state.json` and assembling
the verbatim audit receipt `lab/sa_hierarchy/six_kernel_audit_receipt.txt`.
"""
from __future__ import annotations

import json
import os
import sys
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
OUT_DIR = ROOT / "lab" / "sa_hierarchy"
STATE_PATH = OUT_DIR / "six_kernel_state.json"
OUT_PATH = OUT_DIR / "six_kernel_audit_receipt.txt"
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")

MODULES: dict[str, list[str]] = {
    "SheraliAdamsHierarchyBarrier": [
        "SheraliAdamsHierarchyBarrier.sa_full_all_level_barrier",
        "SheraliAdamsHierarchyBarrier.sa_rounds_needed_for_density",
        "SheraliAdamsHierarchyBarrier.ufull_six_thirteenths_lower",
        "SheraliAdamsHierarchyBarrier.ufull_ti_dual_sound",
        "SheraliAdamsHierarchyBarrier.ufull_ti_upper_W8",
        "SheraliAdamsHierarchyBarrier.ufull_ti_upper_W24",
        "SheraliAdamsHierarchyBarrier.ufull_ti_upper_W36",
        "SheraliAdamsHierarchyBarrier.q6_two_sided_limit_sandwich",
        "SheraliAdamsHierarchyBarrier.ufull_Z7_exact_six_thirteenths",
    ],
    "CutoffFrontierExt": [
        "CutoffFrontierExt.period_ge_412_of_density_277_412",
        "CutoffFrontierExt.word123_free_7",
        "CutoffFrontierExt.word123_has_step8_6ap",
        "CutoffFrontierExt.beta6_7_lower_all_n",
        "CutoffFrontierExt.word412_free_8",
        "CutoffFrontierExt.word412_has_step9_6ap",
        "CutoffFrontierExt.beta6_8_lower_all_n",
        "CutoffFrontierExt.k6_frontier_strict_ladder",
    ],
    "MakerBreaker4AP": [
        "MakerBreaker4AP.es_breaker_wins_breakerTurn",
        "MakerBreaker4AP.es_breaker_wins_makerTurn",
        "MakerBreaker4AP.breaker_wins_12_makerFirst",
        "MakerBreaker4AP.maker_wins_13_makerFirst",
        "MakerBreaker4AP.breaker_wins_16_breakerFirst",
        "MakerBreaker4AP.maker_wins_17_breakerFirst",
        "MakerBreaker4AP.maker_first_4ap_threshold",
        "MakerBreaker4AP.breaker_first_4ap_threshold",
    ],
}


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + env.get("PATH", "")
    return env


def run_step(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    if cmd and cmd[0] == "lake":
        cmd = [LAKE, *cmd[1:]]
    res = subprocess.run(
        cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    return res.returncode, res.stdout, res.stderr


def load_state() -> dict:
    if STATE_PATH.exists():
        return json.loads(STATE_PATH.read_text(encoding="utf-8"))
    return {"steps": {}, "axioms": []}


def save_state(st: dict) -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    STATE_PATH.write_text(json.dumps(st, indent=2) + "\n", encoding="utf-8")


def run_exports(mod: str, targets: list[str], env: dict[str, str], st: dict) -> int:
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        export_path = tmp / f"{mod}.ndjson"
        t0 = time.perf_counter()
        with open(export_path, "wb") as fh:
            res = subprocess.run(
                [LAKE, "env", "leanexport", mod, "--", *targets],
                cwd=str(LEAN_DIR), env=env, stdout=fh, stderr=subprocess.PIPE
            )
        if res.returncode != 0:
            print(f"leanexport {mod} failed:", res.stderr.decode("utf-8", errors="replace"))
            return res.returncode
        nbytes = export_path.stat().st_size
        print(f"  leanexport {mod}: {nbytes:,} B ({time.perf_counter()-t0:.2f}s)", flush=True)

        t0 = time.perf_counter()
        rc, out, err = run_step(["lake", "env", "con-leche", "--verified", str(export_path)], LEAN_DIR, env)
        leche_msg = (out.strip() or err.strip()).replace("\n", " | ")
        msg = f"[5a/6] con-leche --verified {mod} ({nbytes:,} B): exit={rc} ({time.perf_counter()-t0:.2f}s) {leche_msg}"
        print(msg, flush=True)
        if rc != 0:
            return rc
        st["steps"][f"con_leche_{mod}"] = msg

        t0 = time.perf_counter()
        rc, out, err = run_step(["lake", "env", "con-ron", "--verified", str(export_path)], LEAN_DIR, env)
        ron_msg = (out.strip() or err.strip()).replace("\n", " | ")
        msg = f"[5b/6] con-ron --verified {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s) {ron_msg}"
        print(msg, flush=True)
        if rc != 0:
            return rc
        st["steps"][f"con_ron_{mod}"] = msg

        t0 = time.perf_counter()
        nanoda_cfg = tmp / f"nanoda_{mod}.json"
        nanoda_cfg.write_text(json.dumps({
            "export_file_path": str(export_path),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }, indent=2) + "\n", encoding="utf-8")
        rc, out, err = run_step(["lake", "env", "nanoda_bin", str(nanoda_cfg)], LEAN_DIR, env)
        nanoda_msg = (out.strip() or err.strip()).replace("\n", " | ")
        msg = f"[5c/6] nanoda_bin {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s) {nanoda_msg}"
        print(msg, flush=True)
        if rc != 0:
            return rc
        st["steps"][f"nanoda_{mod}"] = msg
    save_state(st)
    return 0


def run_checker(mod: str, paranoid: bool, env: dict[str, str], st: dict) -> int:
    tool = "leanchecker-paranoid" if paranoid else "leanchecker"
    tag = "[4/6]" if paranoid else "[3/6]"
    key = f"{'lcp' if paranoid else 'lc'}_{mod}"
    t0 = time.perf_counter()
    rc, out, err = run_step(["lake", "env", tool, mod], LEAN_DIR, env)
    msg = f"{tag} {tool} {mod}: exit={rc} ({time.perf_counter()-t0:.2f}s)"
    print(msg, flush=True)
    if rc != 0:
        print(out, err)
        return rc
    st["steps"][key] = msg
    save_state(st)
    return 0


def main() -> int:
    phase = "all"
    if len(sys.argv) >= 3 and sys.argv[1] == "--phase":
        phase = sys.argv[2]
    env = make_env()
    st = load_state()
    mod_names = list(MODULES.keys())
    total_thms = sum(len(v) for v in MODULES.values())

    if phase in ("all", "fast"):
        # [1/6] lake build
        t0 = time.perf_counter()
        rc, out, err = run_step(["lake", "build", *mod_names], LEAN_DIR, env)
        msg = f"[1/6] lake build ({len(mod_names)} modules): exit={rc} ({time.perf_counter()-t0:.2f}s)"
        print(msg, flush=True)
        if rc != 0:
            print(out, err); return rc
        st["steps"]["lake_build"] = msg

        # [2/6] Verbatim #print axioms + [6/6] NegativeTamperNew
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            ax_file = tmp / "AuditNewAxioms.lean"
            ax_src = "\n".join([*(f"import {m}" for m in mod_names), "", *(f"#print axioms {t}" for m in mod_names for t in MODULES[m]), ""])
            ax_file.write_text(ax_src, encoding="utf-8")
            t0 = time.perf_counter()
            rc, out, err = run_step(["lake", "env", "lean", str(ax_file)], LEAN_DIR, env)
            ax_text = (out.strip() + ("\n" + err.strip() if err.strip() else "")).strip()
            matched_lines = [ln for ln in ax_text.splitlines() if any(f"'{m}." in ln for m in mod_names)]
            msg = f"[2/6] #print axioms ({len(matched_lines)}/{total_thms} theorems): exit={rc} ({time.perf_counter()-t0:.2f}s)"
            print(msg, flush=True)
            if rc != 0 or len(matched_lines) != total_thms:
                print(ax_text[-2000:]); return 2
            for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
                if bad in ax_text:
                    print(f"FORBIDDEN AXIOM {bad} DETECTED!"); return 3
            st["steps"]["axioms"] = msg
            st["axioms"] = matched_lines

            tamper_file = tmp / "NegativeTamperNew.lean"
            tamper_file.write_text(
                "import MakerBreaker4AP\n"
                "theorem false_maker_wins_12 : MakerBreaker4AP.MakerWins 12 true 0 0 := by\n"
                "  exact MakerBreaker4AP.maker_wins_13_makerFirst\n",
                encoding="utf-8",
            )
            rc_t, _, _ = run_step(["lake", "env", "lean", str(tamper_file)], LEAN_DIR, env)
            if rc_t == 0:
                print("CRITICAL FAILURE: NegativeTamperNew unexpectedly passed!"); return 99
            msg_t = f"[6/6] NegativeTamperNew.lean (false N=12 Maker win): REJECTED cleanly (exit={rc_t})"
            print(msg_t, flush=True)
            st["steps"]["tamper"] = msg_t
        save_state(st)

        # Complete all 5 kernels for fast modules: SheraliAdamsHierarchyBarrier & CutoffFrontierExt
        for mod in ("SheraliAdamsHierarchyBarrier", "CutoffFrontierExt"):
            for paranoid in (False, True):
                rc = run_checker(mod, paranoid, env, st)
                if rc != 0: return rc
            rc = run_exports(mod, MODULES[mod], env, st)
            if rc != 0: return rc

    if phase in ("all", "mb4_lc"):
        rc = run_checker("MakerBreaker4AP", False, env, st)
        if rc != 0: return rc

    if phase in ("all", "mb4_lcp"):
        rc = run_checker("MakerBreaker4AP", True, env, st)
        if rc != 0: return rc

    if phase in ("all", "mb4_ext"):
        rc = run_exports("MakerBreaker4AP", MODULES["MakerBreaker4AP"], env, st)
        if rc != 0: return rc

    if phase in ("all", "finalize"):
        required_keys = ["lake_build", "axioms", "tamper"]
        for mod in mod_names:
            required_keys.extend([f"lc_{mod}", f"lcp_{mod}", f"con_leche_{mod}", f"con_ron_{mod}", f"nanoda_{mod}"])
        missing = [k for k in required_keys if k not in st["steps"]]
        if missing:
            print("MISSING STEPS:", missing)
            return 4
        lines = [
            "=== ERDOS-142 5-INDEPENDENT-KERNEL / 6-RUN LEAN 4.35.0 NUCLEAR AUDIT ===",
            f"Modules ({len(mod_names)}): {', '.join(mod_names)}",
            f"Headline Theorems Audited: {total_thms}",
            st["steps"]["lake_build"],
            st["steps"]["axioms"],
            *("  " + ln for ln in st["axioms"]),
        ]
        for mod in mod_names:
            for prefix in ("lc_", "lcp_", "con_leche_", "con_ron_", "nanoda_"):
                lines.append(st["steps"][f"{prefix}{mod}"])
        lines.append(st["steps"]["tamper"])
        lines.append(f"RESULT: ALL {total_thms} THEOREMS ACROSS {len(mod_names)} MODULES PASSED ALL 5 INDEPENDENT LEAN KERNELS + NEGATIVE TAMPER TEST!")
        full = "\n".join(lines) + "\n"
        OUT_PATH.write_text(full, encoding="utf-8", newline="\n")
        print(full)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
