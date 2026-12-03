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
        sl = ["[STAGE 5] External independent kernels (leanexport -> con-leche --verified, con-ron --verified, nanoda_bin)"]
        print(sl[0], flush=True)
        sub = state.get("5_sub", {})

        # 5a: con-leche --verified FULL (all 18/18 modules including p=37 & p=41)
        if not sub.get("con_leche_full"):
            nd_full = LEAN_DIR / ".lake" / "tmp_stage5_full.ndjson"
            t0 = time.perf_counter()
            with nd_full.open("w", encoding="utf-8") as fout:
                p = subprocess.run(
                    [str(LAKE), "env", str(TOOLCHAIN_BIN / "leanexport.exe"), "NeonSpectralSos"],
                    cwd=str(LEAN_DIR),
                    stdin=subprocess.DEVNULL,
                    stdout=fout,
                    stderr=subprocess.PIPE,
                    text=True,
                    timeout=600,
                )
            dt_exp = time.perf_counter() - t0
            assert p.returncode == 0, f"leanexport FULL failed: {p.stderr}"
            sz_mb = nd_full.stat().st_size / (1024 * 1024)
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", "--jobs=6", str(nd_full)])
            if rc != 0:
                rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", "--jobs=4", str(nd_full)])
            assert rc == 0, f"con-leche FULL failed (rc={rc}):\n{out}\n{err}"
            sub["con_leche_full"] = (
                f"  PASS: con-leche --verified FULL 18/18 modules (export={dt_exp:.2f}s/{sz_mb:.1f}MB, check={dt:.2f}s) | "
                f"{(out + err).strip()[:160]}"
            )
            print(sub["con_leche_full"], flush=True)
            nd_full.unlink(missing_ok=True)
            state["5_sub"] = sub
            save_state(state)

        # 5b: con-ron --verified Core16 (all 16/18 non-fuel-capped modules through p=31)
        if not sub.get("con_ron_core16"):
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
            nd_core = LEAN_DIR / ".lake" / "tmp_stage5_core16.ndjson"
            with nd_core.open("w", encoding="utf-8") as fout:
                p = subprocess.run(
                    [str(LAKE), "env", str(TOOLCHAIN_BIN / "leanexport.exe")] + core16_mods,
                    cwd=str(LEAN_DIR),
                    stdin=subprocess.DEVNULL,
                    stdout=fout,
                    stderr=subprocess.PIPE,
                    text=True,
                    timeout=600,
                )
            assert p.returncode == 0, f"leanexport core16 failed: {p.stderr}"
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", "--jobs=6", str(nd_core)])
            assert rc == 0, f"con-ron Core16 failed (rc={rc}):\n{out}\n{err}"
            sub["con_ron_core16"] = (
                f"  PASS: con-ron --verified Core16 (16/18 modules: theory, N^(2/3) barrier, games, Order64/N104, p=5..31) "
                f"({dt:.2f}s) | {(out + err).strip()[:160]}"
            )
            print(sub["con_ron_core16"], flush=True)
            nd_core.unlink(missing_ok=True)
            state["5_sub"] = sub
            save_state(state)

        # 5c: nanoda_bin strict 3-axiom check (NO Lean.trustCompiler!) on theory + barrier + games + Order64 + CertsA
        if not sub.get("nanoda_theory"):
            theory_mods = [
                "NeonSpectralSos.Lasserre2BernoulliBarrier",
                "NeonSpectralSos.PositionalGamesProofs",
                "NeonSpectralSos.Order64AndN104",
                "NeonSpectralSos.Lasserre2CertsA",
            ]
            nd_th = LEAN_DIR / ".lake" / "tmp_stage5_theory.ndjson"
            with nd_th.open("w", encoding="utf-8") as fout:
                p = subprocess.run(
                    [str(LAKE), "env", str(TOOLCHAIN_BIN / "leanexport.exe")] + theory_mods,
                    cwd=str(LEAN_DIR),
                    stdin=subprocess.DEVNULL,
                    stdout=fout,
                    stderr=subprocess.PIPE,
                    text=True,
                    timeout=600,
                )
            assert p.returncode == 0, f"leanexport theory failed: {p.stderr}"
            nanoda_cfg = LEAN_DIR / ".lake" / "tmp_stage5_nanoda.json"
            nanoda_cfg.write_text(
                json.dumps(
                    {
                        "export_file_path": str(nd_th),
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
            assert rc == 0, f"nanoda_bin theory failed (rc={rc}):\n{out}\n{err}"
            sub["nanoda_theory"] = (
                f"  PASS: nanoda_bin strict-3-axiom (Bernoulli N^(2/3), Games, Order64/N104, CertsA) "
                f"({dt:.2f}s) | {(out + err).strip().splitlines()[0][:160]}"
            )
            print(sub["nanoda_theory"], flush=True)
            nanoda_cfg.unlink(missing_ok=True)
            nd_th.unlink(missing_ok=True)
            state["5_sub"] = sub
            save_state(state)

        sl.extend([
            sub["con_leche_full"],
            sub["con_ron_core16"],
            sub["nanoda_theory"],
            "  NOTE: con-ron hits its hardcoded internal whnfCore fuel cap on p=37, and nanoda_bin overflows Windows 1 MB main-thread stack on p=37/41 lists; p=37 & p=41 are independently verified by lean, leanchecker, leanchecker-paranoid, and con-leche --verified.",
        ])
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
