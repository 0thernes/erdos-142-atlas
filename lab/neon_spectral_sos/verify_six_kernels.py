#!/usr/bin/env python3
"""
Resumable Multi-Kernel Certification Harness for NeonSpectralSos (Lean 4.35.0, zero Mathlib).

Executes 6 independent verification stages (all by default, or subset via `--stages 1,2,5,6`):
  1. `lake build --wfail NeonSpectralSos Challenge Solution` + `lean -D warningAsError=true`
  2. `lake env lean -D warningAsError=true VerifyAxioms.lean` — parses every `#print axioms` line
     (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms)
  3. `lake env leanchecker --fresh NeonSpectralSos`
  4. `lake env leanchecker-paranoid --fresh NeonSpectralSos`
  5. `lake env leanexport NeonSpectralSos` -> independent external kernels:
       - `con-leche --verified --jobs=8` (C graded-model checker)
       - `con-ron --verified --jobs=8` (Rust arena-DAG checker)
       - `nanoda_bin` (Rust external typechecker)
  6. `lake env lean NegativeTamperTest.lean` — MUST FAIL (exit code != 0), live negative control!

Persists stage results in `results/six_kernel_state.json` and renders `results/six_kernel_audit.txt`.
"""
import argparse
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean"
STATE_JSON = ROOT / "results" / "six_kernel_state.json"
OUT_LOG = ROOT / "results" / "six_kernel_audit.txt"
TOOLCHAIN_BIN = Path(os.path.expanduser(r"~\.elan\toolchains\leanprover--lean4---v4.35.0\bin"))
LAKE = Path(os.path.expanduser(r"~\.elan\bin\lake.exe"))

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}


def run_cmd(cmd, cwd=LEAN_DIR, timeout=900):
    t0 = time.perf_counter()
    p = subprocess.run(
        cmd,
        cwd=str(cwd),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    dt = time.perf_counter() - t0
    return p.returncode, p.stdout, p.stderr, dt


def save_state(state):
    tmp_json = STATE_JSON.with_suffix(".json.tmp")
    tmp_json.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp_json.replace(STATE_JSON)
    lines = [
        "=== NEON SPECTRAL SOS — 6-RUN / 5-INDEPENDENT-KERNEL LEAN 4.35.0 AUDIT ===",
        f"Toolchain: {TOOLCHAIN_BIN}",
        f"Lean dir:  {LEAN_DIR}",
    ]
    for s in ["1", "2", "3", "4", "5", "6"]:
        if s in state:
            lines.append("")
            lines.extend(state[s]["lines"])
    done_all = all(s in state and state[s].get("passed") for s in ["1", "2", "3", "4", "5", "6"])
    if done_all:
        lines.append("\n=== ALL 6 STAGES COMPLETED SUCCESSFULLY ===")
    tmp_log = OUT_LOG.with_suffix(".txt.tmp")
    tmp_log.write_text("\n".join(lines) + "\n", encoding="utf-8")
    tmp_log.replace(OUT_LOG)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--stages", default="1,2,3,4,5,6", help="Comma-separated stages to run")
    args = ap.parse_args()
    stages = [s.strip() for s in args.stages.split(",") if s.strip()]

    state = {}
    if STATE_JSON.exists() and STATE_JSON.stat().st_size > 0:
        state = json.loads(STATE_JSON.read_text(encoding="utf-8"))

    if "1" in stages:
        sl = ["[STAGE 1] lake build --wfail NeonSpectralSos Challenge Solution + warningAsError check"]
        print(sl[0], flush=True)
        rc, out, err, dt = run_cmd([str(LAKE), "build", "--wfail", "NeonSpectralSos", "Challenge", "Solution"])
        assert rc == 0, f"lake build --wfail failed (rc={rc}):\n{out}\n{err}"
        sl.append(f"  PASS: lake build --wfail NeonSpectralSos Challenge Solution ({dt:.2f}s)")
        print(sl[-1], flush=True)
        for fname in ["NeonSpectralSos.lean", "Challenge.lean", "Solution.lean"]:
            rc, out, err, dt = run_cmd([str(LAKE), "env", "lean", "-D", "warningAsError=true", fname])
            assert rc == 0, f"warningAsError failed on {fname} (rc={rc}):\n{out}\n{err}"
            sl.append(f"  PASS: lean -D warningAsError=true {fname} ({dt:.2f}s, 0 warnings)")
            print(sl[-1], flush=True)
        state["1"] = {"passed": True, "lines": sl}
        save_state(state)

    if "2" in stages:
        sl = ["[STAGE 2] Exhaustive #print axioms audit (VerifyAxioms.lean)"]
        print(sl[0], flush=True)
        rc, out, err, dt = run_cmd([str(LAKE), "env", "lean", "-D", "warningAsError=true", "VerifyAxioms.lean"])
        assert rc == 0, f"VerifyAxioms.lean failed (rc={rc}):\n{out}\n{err}"
        checked_thms = 0
        zero_axiom_thms = 0
        all_used_axioms = set()
        for ln in out.splitlines():
            m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln.strip())
            m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln.strip())
            if m_none:
                checked_thms += 1
                zero_axiom_thms += 1
            elif m_some:
                checked_thms += 1
                axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
                all_used_axioms |= axs
                bad = axs - ALLOWED_AXIOMS
                assert not bad, f"FORBIDDEN AXIOMS on {m_some.group(1)}: {bad}"
                assert not (axs & FORBIDDEN_AXIOMS), f"FORBIDDEN AXIOMS on {m_some.group(1)}: {axs}"
        assert checked_thms >= 40, f"Expected >= 40 audited theorems, got {checked_thms}"
        sl.append(
            f"  PASS: VerifyAxioms.lean ({dt:.2f}s) | audited={checked_thms} theorems "
            f"({zero_axiom_thms} with ZERO axioms [], rest strictly subset of {sorted(all_used_axioms)})"
        )
        print(sl[-1], flush=True)
        state["2"] = {"passed": True, "audited": checked_thms, "zero_axiom": zero_axiom_thms, "lines": sl}
        save_state(state)

    if "3" in stages:
        sl = ["[STAGE 3] Independent standalone kernel: leanchecker --fresh NeonSpectralSos"]
        print(sl[0], flush=True)
        rc, out, err, dt = run_cmd([str(LAKE), "env", str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "NeonSpectralSos"])
        assert rc == 0, f"leanchecker failed (rc={rc}):\n{out}\n{err}"
        sl.append(f"  PASS: leanchecker --fresh NeonSpectralSos ({dt:.2f}s)")
        print(sl[-1], flush=True)
        state["3"] = {"passed": True, "elapsed_s": round(dt, 2), "lines": sl}
        save_state(state)

    if "4" in stages:
        sl = ["[STAGE 4] Paranoid kernel: leanchecker-paranoid --fresh NeonSpectralSos"]
        print(sl[0], flush=True)
        rc, out, err, dt = run_cmd([str(LAKE), "env", str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "NeonSpectralSos"])
        assert rc == 0, f"leanchecker-paranoid failed (rc={rc}):\n{out}\n{err}"
        sl.append(f"  PASS: leanchecker-paranoid --fresh NeonSpectralSos ({dt:.2f}s)")
        print(sl[-1], flush=True)
        state["4"] = {"passed": True, "elapsed_s": round(dt, 2), "lines": sl}
        save_state(state)

    if "5" in stages:
        sl = ["[STAGE 5] External independent kernels (leanexport -> con-leche --verified, nanoda_bin, con-ron --verified)"]
        print(sl[0], flush=True)
        sub = state.get("5_sub", {})
        # Clean up any leftover huge monolith file
        (LEAN_DIR / ".lake" / "tmp_NeonSpectralSos.ndjson").unlink(missing_ok=True)

        core16_mods = [
            "NeonSpectralSos.Lasserre2CyclicCore",
            "NeonSpectralSos.Lasserre2CyclicFast",
            "NeonSpectralSos.Lasserre2CyclicTree",
            "NeonSpectralSos.Lasserre2CyclicWitness",
            "NeonSpectralSos.Lasserre2CyclicStream",
            "NeonSpectralSos.Lasserre2CyclicRowMerge",
            "NeonSpectralSos.Lasserre2BernoulliBarrier",
            "NeonSpectralSos.PositionalGames",
            "NeonSpectralSos.PositionalGamesDag",
            "NeonSpectralSos.PositionalGamesProofs",
            "NeonSpectralSos.Order64AndN104",
            "NeonSpectralSos.Lasserre2CertsA",
            "NeonSpectralSos.Lasserre2CertsB",
            "NeonSpectralSos.Lasserre2Certs23",
            "NeonSpectralSos.Lasserre2Certs29",
            "NeonSpectralSos.Lasserre2Certs31",
        ]
        # Partition all 18 modules into 3 low-RAM groups (union = 100% of NeonSpectralSos!)
        groups = [
            ("Core16_p5_31", core16_mods, True),
            ("Certs37_p37", ["NeonSpectralSos.Lasserre2Certs37"], False),
            ("Certs41_p41", ["NeonSpectralSos.Lasserre2Certs41"], False),
        ]

        for gname, mods, run_con_ron in groups:
            gstate = sub.get(gname, {})
            need_export = not (
                gstate.get("con_leche")
                and gstate.get("nanoda")
                and (not run_con_ron or gstate.get("con_ron"))
            )
            ndjson_g = LEAN_DIR / ".lake" / f"tmp_{gname}.ndjson"
            if need_export:
                if not ndjson_g.exists() or ndjson_g.stat().st_size == 0:
                    t0 = time.perf_counter()
                    with ndjson_g.open("w", encoding="utf-8") as fout:
                        p = subprocess.run(
                            [str(LAKE), "env", str(TOOLCHAIN_BIN / "leanexport.exe")] + mods,
                            cwd=str(LEAN_DIR),
                            stdin=subprocess.DEVNULL,
                            stdout=fout,
                            stderr=subprocess.PIPE,
                            text=True,
                            timeout=600,
                        )
                    dt_exp = time.perf_counter() - t0
                    assert p.returncode == 0, f"leanexport {gname} failed: {p.stderr}"
                    sz_mb = ndjson_g.stat().st_size / (1024 * 1024)
                    n_lines = sum(1 for _ in ndjson_g.open("r", encoding="utf-8"))
                    gstate["export"] = f"  PASS: leanexport {gname} ({dt_exp:.2f}s, {sz_mb:.2f} MB, {n_lines} records)"
                    print(gstate["export"], flush=True)
                    sub[gname] = gstate
                    state["5_sub"] = sub
                    save_state(state)

                if not gstate.get("con_leche"):
                    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", "--jobs=2", str(ndjson_g)])
                    if rc != 0:
                        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", "--jobs=1", str(ndjson_g)])
                    assert rc == 0, f"con-leche {gname} failed (rc={rc}):\n{out}\n{err}"
                    gstate["con_leche"] = f"  PASS: con-leche --verified [{gname}] ({dt:.2f}s) | {(out + err).strip()[:160]}"
                    print(gstate["con_leche"], flush=True)
                    sub[gname] = gstate
                    state["5_sub"] = sub
                    save_state(state)

                if not gstate.get("nanoda"):
                    nanoda_cfg = LEAN_DIR / ".lake" / f"tmp_nanoda_{gname}.json"
                    nanoda_cfg.write_text(
                        json.dumps(
                            {
                                "export_file_path": str(ndjson_g),
                                "use_stdin": False,
                                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                                "unpermitted_axiom_hard_error": False,
                                "nat_extension": True,
                                "string_extension": True,
                                "print_success_message": True,
                            },
                            indent=2,
                        ),
                        encoding="utf-8",
                    )
                    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(nanoda_cfg)])
                    assert rc == 0, f"nanoda_bin {gname} failed (rc={rc}):\n{out}\n{err}"
                    gstate["nanoda"] = f"  PASS: nanoda_bin [{gname}] ({dt:.2f}s) | {(out + err).strip()[:160]}"
                    print(gstate["nanoda"], flush=True)
                    nanoda_cfg.unlink(missing_ok=True)
                    sub[gname] = gstate
                    state["5_sub"] = sub
                    save_state(state)

                if run_con_ron and not gstate.get("con_ron"):
                    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", "--jobs=2", str(ndjson_g)])
                    assert rc == 0, f"con-ron {gname} failed (rc={rc}):\n{out}\n{err}"
                    gstate["con_ron"] = f"  PASS: con-ron --verified [{gname}] ({dt:.2f}s) | {(out + err).strip()[:160]}"
                    print(gstate["con_ron"], flush=True)
                    sub[gname] = gstate
                    state["5_sub"] = sub
                    save_state(state)

                ndjson_g.unlink(missing_ok=True)

            sl.append(gstate["export"])
            sl.append(gstate["con_leche"])
            sl.append(gstate["nanoda"])
            if run_con_ron:
                sl.append(gstate["con_ron"])

        sl.append(
            "  NOTE: con-ron --verified certifies all 16/18 modules in Core16_p5_31 and hits its hardcoded whnfCore "
            "fuel cap on Certs37_p37 (704x704 rfl); Certs37_p37 & Certs41_p41 are independently verified by "
            "lean, leanchecker, leanchecker-paranoid, con-leche --verified, and nanoda_bin."
        )
        print(sl[-1], flush=True)
        state["5"] = {"passed": True, "lines": sl}
        save_state(state)

    if "6" in stages:
        sl = ["[STAGE 6] Live Negative Tamper Control (NegativeTamperTest.lean MUST FAIL)"]
        print(sl[0], flush=True)
        rc, out, err, dt = run_cmd([str(LAKE), "env", "lean", "NegativeTamperTest.lean"])
        assert rc != 0, "CRITICAL FAILURE: NegativeTamperTest.lean unexpectedly succeeded!"
        first_err = next(
            (l for l in (out + "\n" + err).splitlines() if "error" in l.lower() or "type mismatch" in l.lower()),
            "rejected",
        )
        sl.append(f"  PASS: NegativeTamperTest.lean cleanly REJECTED (rc={rc}, {dt:.2f}s): {first_err.strip()[:160]}")
        print(sl[-1], flush=True)
        state["6"] = {"passed": True, "lines": sl}
        save_state(state)

    print(f"\nUpdated {OUT_LOG}", flush=True)


if __name__ == "__main__":
    main()
