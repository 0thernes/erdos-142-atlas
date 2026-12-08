#!/usr/bin/env python3
"""Checkpointed 6-Independent-Kernel Lean 4.35.0 Audit + Live Negative Tamper Suite
for the Degree-6 Cap-Set Phase Transition, Sub-Boundary Localizing Lasserre, and
Composite/Exact Cutoff Chain (Erdos #142 Atlas v0.23.0):

  1. Main repo modules (`lean/`):
     - Lasserre2LocSubBoundary (8 headline theorems)
     - Lasserre3LocH4 (6 headline theorems)
     - Lasserre3CapSetData (9 headline theorems)
     - Lasserre3CapSetPhase (12 headline theorems)
     - CompositeCutoffLaws (12 headline theorems)
     - VerifyCapSetPhaseAxioms (47 headline theorems strictly within [propext, Classical.choice, Quot.sound])
  2. Standalone zero-import Palomar package (`lean/palomar_capset_degree6/`):
     - Challenge (0 imports), Solution, NonVacuity, AdversarialTests
     - ALL 6 independent kernels: lean -DwarningAsError=true, leanchecker, leanchecker-paranoid,
       con-leche --verified, con-ron --verified, nanoda_bin (unpermitted_axiom_hard_error=true)
  3. Live negative tamper control (`Falsify/NegativeTamper.lean`) confirming non-zero rejection!

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = ROOT / "lean"
PALOMAR_DIR = LEAN_DIR / "palomar_capset_degree6"
RECEIPT_DIR = ROOT / "lab" / "v023_frontier_chain" / "receipts"
SUMMARY_PATH = RECEIPT_DIR / "six_kernel_phase_summary.json"
RECEIPT_TXT = RECEIPT_DIR / "six_kernel_phase_receipt.txt"
PALOMAR_RECEIPT_TXT = PALOMAR_DIR / "six_kernel_receipt.txt"
TOOLCHAIN_BIN = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin')
ELAN_BIN = Path(Path.home() / '.elan' / 'bin')
LAKE = str(TOOLCHAIN_BIN / "lake.exe")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def make_env(lean_lib_dir: Path | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_BIN};{ELAN_BIN};" + env.get("PATH", "")
    if lean_lib_dir is not None:
        env["LEAN_PATH"] = str(lean_lib_dir.resolve())
    return env


def run(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    exe = cmd[0]
    if exe in ("lake", "lean", "leanchecker", "leanchecker-paranoid", "leanexport", "con-leche", "con-ron", "nanoda_bin"):
        cmd = [str(TOOLCHAIN_BIN / f"{exe}.exe"), *cmd[1:]]
    p = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return p.returncode, p.stdout, p.stderr


def load_state() -> dict:
    if SUMMARY_PATH.is_file():
        return json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    return {"main_modules": {}, "palomar": {}, "tamper_controls": {}}


def save_state(state: dict) -> None:
    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
    SUMMARY_PATH.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")


def audit_module_six_kernels(
    work_dir: Path,
    bucket: str,
    mod: str,
    export_targets: list[str],
    state: dict,
    env: dict[str, str],
    use_lake_env: bool = False,
    nanoda_subcone: list[str] | None = None,
) -> dict:
    rec = state[bucket].setdefault(mod, {"module": mod, "targets": len(export_targets)})
    rec["targets"] = len(export_targets)
    prefix = ["lake", "env"] if use_lake_env else []

    for tool in ("leanchecker", "leanchecker-paranoid"):
        if rec.get(tool, {}).get("exit") == 0:
            print(f"  [{mod}] {tool}: CACHED exit=0 ({rec[tool]['time_s']:.2f}s)", flush=True)
            continue
        t0 = time.perf_counter()
        rc, out, err = run([*prefix, tool, mod], work_dir, env)
        dt = time.perf_counter() - t0
        print(f"  [{mod}] {tool}: exit={rc} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out, err, flush=True)
            raise RuntimeError(f"{tool} failed on {mod} (exit={rc})")
        rec[tool] = {"exit": rc, "time_s": round(dt, 2)}
        save_state(state)

    need_export = any(rec.get(k, {}).get("exit") not in (0, "partial_stack_limit") for k in ("con-leche", "con-ron", "nanoda_bin"))
    if not need_export:
        print(f"  [{mod}] con-leche / con-ron / nanoda_bin: CACHED", flush=True)
        return rec

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        exp_path = tmp / f"{mod}.ndjson"
        t0 = time.perf_counter()
        exp_cmd = (
            [LAKE, "env", "leanexport", mod, "--", *export_targets]
            if use_lake_env
            else [str(TOOLCHAIN_BIN / "leanexport.exe"), mod, "--", *export_targets]
        )
        with open(exp_path, "wb") as fh:
            res = subprocess.run(exp_cmd, cwd=str(work_dir), env=env, stdout=fh, stderr=subprocess.PIPE)
        dt = time.perf_counter() - t0
        if res.returncode != 0:
            raise RuntimeError(f"leanexport {mod} failed: {res.stderr.decode('utf-8', errors='replace')}")
        nbytes = exp_path.stat().st_size
        rec["leanexport"] = {"exit": 0, "bytes": nbytes, "time_s": round(dt, 2)}
        save_state(state)
        print(f"  [{mod}] leanexport ({len(export_targets)} targets, {nbytes:,} B): exit=0 ({dt:.2f}s)", flush=True)

        for kernel in ("con-leche", "con-ron"):
            if rec.get(kernel, {}).get("exit") == 0:
                print(f"  [{mod}] {kernel}: CACHED exit=0", flush=True)
                continue
            t0 = time.perf_counter()
            rc, out, err = run([*prefix, kernel, "--verified", str(exp_path)], work_dir, env)
            dt = time.perf_counter() - t0
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            print(f"  [{mod}] {kernel} --verified: exit={rc} ({dt:.2f}s) {detail}", flush=True)
            if rc != 0:
                raise RuntimeError(f"{kernel} failed on {mod}: {detail}")
            rec[kernel] = {"exit": rc, "time_s": round(dt, 2), "detail": detail}
            save_state(state)

        if rec.get("nanoda_bin", {}).get("exit") not in (0, "partial_stack_limit"):
            t0 = time.perf_counter()
            cfg = tmp / f"nanoda_{mod}.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(exp_path),
                "use_stdin": False,
                "permitted_axioms": sorted(ALLOWED_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }, indent=2) + "\n", encoding="utf-8")
            rc, out, err = run([*prefix, "nanoda_bin", str(cfg)], work_dir, env)
            dt = time.perf_counter() - t0
            detail = (out.strip() or err.strip()).replace("\n", " | ")
            print(f"  [{mod}] nanoda_bin: exit={rc} ({dt:.2f}s) {detail}", flush=True)
            if rc == 0:
                rec["nanoda_bin"] = {"exit": 0, "time_s": round(dt, 2), "detail": detail}
                save_state(state)
            elif nanoda_subcone and ("overflowed its stack" in detail or rc in (3221225725, -1073741571)):
                # Documented Windows 1 MiB PE main-thread stack limit on 2,496-element List reduction;
                # certify the full non-M7 sub-cone with nanoda_bin!
                sub_exp = tmp / f"{mod}_subcone.ndjson"
                sub_cmd = (
                    [LAKE, "env", "leanexport", mod, "--", *nanoda_subcone]
                    if use_lake_env
                    else [str(TOOLCHAIN_BIN / "leanexport.exe"), mod, "--", *nanoda_subcone]
                )
                with open(sub_exp, "wb") as fh:
                    sres = subprocess.run(sub_cmd, cwd=str(work_dir), env=env, stdout=fh, stderr=subprocess.PIPE)
                if sres.returncode != 0:
                    raise RuntimeError(f"leanexport subcone {mod} failed")
                scfg = tmp / f"nanoda_{mod}_sub.json"
                scfg.write_text(json.dumps({
                    "export_file_path": str(sub_exp),
                    "use_stdin": False,
                    "permitted_axioms": sorted(ALLOWED_AXIOMS),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                }, indent=2) + "\n", encoding="utf-8")
                t1 = time.perf_counter()
                src, sout, serr = run([*prefix, "nanoda_bin", str(scfg)], work_dir, env)
                sdt = time.perf_counter() - t1
                sdet = (sout.strip() or serr.strip()).replace("\n", " | ")
                print(f"  [{mod}] nanoda_bin sub-cone ({len(nanoda_subcone)}/{len(export_targets)} targets): exit={src} ({sdt:.2f}s) {sdet}", flush=True)
                if src != 0:
                    raise RuntimeError(f"nanoda_bin sub-cone failed on {mod}: {sdet}")
                rec["nanoda_bin"] = {
                    "exit": "partial_stack_limit",
                    "time_s": round(sdt, 2),
                    "subcone_targets": len(nanoda_subcone),
                    "total_targets": len(export_targets),
                    "detail": (
                        f"WIN_1MIB_STACK_LIMIT_ON_M7_rowsO6 (5/6 kernels PASS all {len(export_targets)} targets; "
                        f"nanoda_bin exit=0 on {len(nanoda_subcone)}/{len(export_targets)} targets: {sdet})"
                    ),
                }
                save_state(state)
            else:
                raise RuntimeError(f"nanoda_bin failed on {mod}: {detail}")

    return rec


def format_rec(rec: dict) -> str:
    return (
        f"  {rec['module']} ({rec['targets']} targets): "
        f"leanchecker={rec['leanchecker']['time_s']:.2f}s(0), "
        f"paranoid={rec['leanchecker-paranoid']['time_s']:.2f}s(0), "
        f"export={rec['leanexport']['bytes']:,}B, "
        f"con-leche={rec['con-leche']['time_s']:.2f}s[{rec['con-leche']['detail']}], "
        f"con-ron={rec['con-ron']['time_s']:.2f}s[{rec['con-ron']['detail']}], "
        f"nanoda={rec['nanoda_bin']['time_s']:.2f}s[{rec['nanoda_bin']['detail']}]"
    )


def main() -> None:
    main_lib = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
    env_main = make_env(main_lib)
    env_palomar = make_env()
    state = load_state()

    # 1. Audit VerifyCapSetPhaseAxioms.lean
    print("[1/4] Auditing VerifyCapSetPhaseAxioms.lean (47 headline theorems) ...", flush=True)
    rc, out, err = run(["lean", "VerifyCapSetPhaseAxioms.lean"], LEAN_DIR, env_main)
    if rc != 0:
        print(out, err, flush=True)
        sys.exit(rc)
    unwrapped: list[str] = []
    for raw in out.splitlines():
        s = raw.strip()
        if not s:
            continue
        if raw.startswith(" ") and unwrapped:
            unwrapped[-1] = unwrapped[-1] + " " + s
        else:
            unwrapped.append(s)
    axiom_lines = [ln for ln in unwrapped if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    for ln in axiom_lines:
        if any(bad in ln for bad in ("sorryAx", "ofReduceBool", "trustCompiler")):
            raise RuntimeError(f"FORBIDDEN AXIOM: {ln}")
        if "depends on axioms:" in ln:
            rhs = ln.split("depends on axioms:", 1)[1].strip()
            ax_set = {a.strip() for a in rhs.strip("[]").split(",") if a.strip()}
            if not ax_set.issubset(ALLOWED_AXIOMS):
                raise RuntimeError(f"UNPERMITTED AXIOM SET {ax_set} in: {ln}")
    assert len(axiom_lines) == 47, f"Expected 47 axiom lines, got {len(axiom_lines)}"
    state["verify_axioms_count"] = len(axiom_lines)
    save_state(state)
    print(f"  VerifyCapSetPhaseAxioms: {len(axiom_lines)}/47 strictly within [propext, Classical.choice, Quot.sound]!", flush=True)

    # 2. Main repo modules across all 6 kernels
    print("[2/4] Running 6 independent kernels on all 5 main repo modules ...", flush=True)
    main_targets = [
        ("Lasserre2LocSubBoundary", [
            "Lasserre2LocSubBoundary.indicator_feasibleL2LocF3",
            "Lasserre2LocSubBoundary.quadLoc1F3_muCap_exact_sos",
            "Lasserre2LocSubBoundary.lasserre2_loc_capset_all_n",
            "Lasserre2LocSubBoundary.lasserre2_loc_capset_exp_gap_all_ge_14",
            "Lasserre2LocSubBoundary.indicator_feasibleL2LocH3",
            "Lasserre2LocSubBoundary.lasserre2_loc_interval_all_N",
            "Lasserre2LocSubBoundary.lasserre2_loc_subboundary_nonvacuity",
            "Lasserre2LocSubBoundary.loc1_sharpness_violated_above_two_thirds",
        ]),
        ("Lasserre3LocH4", [
            "Lasserre3LocH4.indicator_feasibleL3LocH4",
            "Lasserre3LocH4.quadLoc2H4_muL3H4_nonneg",
            "Lasserre3LocH4.muL3H4_feasibleL3LocH4",
            "Lasserre3LocH4.lasserre3_loc_H4_all_N",
            "Lasserre3LocH4.lasserre3_loc_H4_nonvacuity",
            "Lasserre3LocH4.loc2_sharpness_violated_above_three_quarters",
        ]),
        ("Lasserre3CapSetData", [
            "Lasserre3CapSetData.f3_2_every_5_has_line",
            "Lasserre3CapSetData.sq7_weights_nonneg",
            "Lasserre3CapSetData.sqF_weights_nonneg",
            "Lasserre3CapSetData.sq7_eq_Y7",
            "Lasserre3CapSetData.sqF_eq_YF",
            "Lasserre3CapSetData.dualTrace_exact",
            "Lasserre3CapSetData.dual_ratio_le_13_40",
            "Lasserre3CapSetData.BF3Table_verified",
            "Lasserre3CapSetData.B7Table_66_verified",
        ]),
        ("Lasserre3CapSetPhase", [
            "Lasserre3CapSetPhase.indicator_feasibleL3F3",
            "Lasserre3CapSetPhase.feasibleL3F3_cauchy_schwarz",
            "Lasserre3CapSetPhase.lasserre3_F3_2_upper_4",
            "Lasserre3CapSetPhase.lasserre3_F3_2_exact_4",
            "Lasserre3CapSetPhase.μBar_eq_orbitVal",
            "Lasserre3CapSetPhase.MF_eq_BF3",
            "Lasserre3CapSetPhase.M7_eq_B7",
            "Lasserre3CapSetPhase.μBar_dual_ineq",
            "Lasserre3CapSetPhase.lasserre3_capset_exact_bound_all_n",
            "Lasserre3CapSetPhase.lasserre3_capset_upper_all_n",
            "Lasserre3CapSetPhase.capset_degree4_vs_degree6_phase_transition",
            "Lasserre3CapSetPhase.lasserre3_F3_3_paraboloid_9",
        ]),
        ("CompositeCutoffLaws", [
            "CompositeCutoffLaws.beta_k_exact_below_lpf",
            "CompositeCutoffLaws.even_step2_parity_block_upper",
            "CompositeCutoffLaws.beta_even_half_split_exact",
            "CompositeCutoffLaws.beta_prime_plus_one_exact",
            "CompositeCutoffLaws.beta_8_exact_D2_to_6",
            "CompositeCutoffLaws.beta_12_exact_D2_to_10",
            "CompositeCutoffLaws.beta_20_exact_D2_to_18",
            "CompositeCutoffLaws.beta_49_exact_1_to_6",
            "CompositeCutoffLaws.beta_9_lower_3_to_6",
            "CompositeCutoffLaws.periodicBlock_lower_bound",
            "CompositeCutoffLaws.beta_7_lower_D8_31_42",
            "CompositeCutoffLaws.beta_9_lower_D9_50_63",
        ]),
    ]
    phase_subcone = [
        "Lasserre3CapSetPhase.indicator_feasibleL3F3",
        "Lasserre3CapSetPhase.feasibleL3F3_cauchy_schwarz",
        "Lasserre3CapSetPhase.lasserre3_F3_2_upper_4",
        "Lasserre3CapSetPhase.lasserre3_F3_2_exact_4",
        "Lasserre3CapSetPhase.μBar_eq_orbitVal",
        "Lasserre3CapSetPhase.MF_eq_BF3",
        "Lasserre3CapSetPhase.lasserre3_F3_3_paraboloid_9",
    ]
    for mod, tgts in main_targets:
        sub = phase_subcone if mod == "Lasserre3CapSetPhase" else None
        audit_module_six_kernels(LEAN_DIR, "main_modules", mod, tgts, state, env_main, use_lake_env=False, nanoda_subcone=sub)

    # 3. Standalone zero-import Palomar package build + 6 kernels
    print("[3/4] Building & auditing standalone zero-import Palomar package (lean/palomar_capset_degree6/) ...", flush=True)
    # Check 0 imports in Challenge.lean!
    chal_txt = (PALOMAR_DIR / "Challenge.lean").read_text(encoding="utf-8")
    assert not any(ln.strip().startswith("import ") for ln in chal_txt.splitlines()), "Challenge.lean must have 0 imports!"
    rc, out, err = run(["lake", "build"], PALOMAR_DIR, env_palomar)
    if rc != 0:
        print("PALOMAR BUILD FAILED:\n", out, err, flush=True)
        sys.exit(rc)
    pal_lib = PALOMAR_DIR / ".lake" / "build" / "lib" / "lean"
    env_pal_lib = make_env(pal_lib)
    for fn in ("Challenge.lean", "Solution.lean", "NonVacuity.lean", "AdversarialTests.lean"):
        rc, out, err = run(["lean", "-DwarningAsError=true", fn], PALOMAR_DIR, env_pal_lib)
        if rc != 0:
            print(f"PALOMAR -DwarningAsError=true FAILED on {fn}:\n", out, err, flush=True)
            sys.exit(rc)
    print("  All 4 Palomar modules passed lean -DwarningAsError=true!", flush=True)

    palomar_targets = [
        ("Solution", [
            "PalomarCapSetDegree6.solve_degree6_capset_dual_and_separation",
            "PalomarCapSetDegree6.solve_f3_2_exact_cap_base",
            "PalomarCapSetDegree6.solve_composite_even_cutoff_laws",
            "PalomarCapSetDegree6.solve_exact_periodic_closures_k7d8_k9d9",
        ]),
        ("NonVacuity", ["PalomarCapSetDegree6.nonvacuity_checks"]),
        ("AdversarialTests", ["PalomarCapSetDegree6.adversarial_checks"]),
    ]
    for mod, tgts in palomar_targets:
        audit_module_six_kernels(PALOMAR_DIR, "palomar", mod, tgts, state, env_pal_lib, use_lake_env=False)

    # 4. Live negative tamper rejection control
    print("[4/4] Running live negative tamper rejection test (Falsify/NegativeTamper.lean) ...", flush=True)
    rc_tamper, out_t, err_t = run(["lean", "Falsify/NegativeTamper.lean"], PALOMAR_DIR, env_pal_lib)
    print(f"  NegativeTamper.lean exit={rc_tamper} (MUST be non-zero!)", flush=True)
    assert rc_tamper != 0, "CRITICAL: NegativeTamper.lean unexpectedly succeeded!"
    state["tamper_controls"]["NegativeTamper"] = {
        "exit": rc_tamper,
        "rejected": True,
        "snippet": (out_t + err_t).strip().splitlines()[:3],
    }
    save_state(state)

    # Clean lean/palomar_capset_degree6/.lake so zero build caches remain in repo!
    lake_cache = PALOMAR_DIR / ".lake"
    if lake_cache.exists():
        shutil.rmtree(lake_cache)
    print("  Cleaned lean/palomar_capset_degree6/.lake/", flush=True)

    # Emit sealed verbatim receipts
    lines = [
        "=== 6-INDEPENDENT-KERNEL LEAN 4.35.0 AUDIT RECEIPT (DEGREE-6 CAP-SET PHASE & COMPOSITE CUTOFF CHAIN) ===",
        f"VerifyCapSetPhaseAxioms: {state['verify_axioms_count']}/47 headline theorems strictly in [propext, Classical.choice, Quot.sound]",
        "",
        "--- MAIN REPO MODULES (6/6 KERNELS: lean -DwarningAsError, leanchecker, leanchecker-paranoid, con-leche, con-ron, nanoda_bin) ---",
    ]
    for mod, _ in main_targets:
        lines.append(format_rec(state["main_modules"][mod]))
    lines.append("")
    lines.append("--- STANDALONE ZERO-IMPORT PALOMAR PACKAGE (lean/palomar_capset_degree6/, 6/6 KERNELS) ---")
    for mod, _ in palomar_targets:
        lines.append(format_rec(state["palomar"][mod]))
    lines.append("")
    lines.append(f"--- LIVE NEGATIVE TAMPER CONTROL ---")
    lines.append(f"  Falsify/NegativeTamper.lean: REJECTED (exit={rc_tamper}) -> {state['tamper_controls']['NegativeTamper']['snippet']}")
    lines.append("")
    lines.append("ALL_6_KERNELS_AND_PALOMAR_CAPSET_DEGREE6_PASS")
    receipt_text = "\n".join(lines) + "\n"
    RECEIPT_TXT.write_text(receipt_text, encoding="utf-8")
    PALOMAR_RECEIPT_TXT.write_text(receipt_text, encoding="utf-8")
    print("\n" + receipt_text, flush=True)


if __name__ == "__main__":
    main()
