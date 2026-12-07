#!/usr/bin/env python3
"""Build or check the computational-certificate inventory (Grok seat).

A row is a computational claim together with its certificate kind:
witness, cake_lpr (LRAT checked), computer-assisted (upper certificate /
periodic word), or unchecked. Run from the repository root:

    python3 -B grok-dossier/certs/inventory.py          # write inventory.tsv
    python3 -B grok-dossier/certs/inventory.py --check  # exit 1 if stale
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "inventory.tsv"
CYC = Path(__file__).resolve().parent / "cyclic_k4_d22" / "results.jsonl"
FIELDS = ["id", "claim", "kind", "label", "evidence", "note"]


def rows() -> list[dict[str, str]]:
    out: list[dict[str, str]] = []
    sat = ROOT / "grok-dossier/lab/verified_sat/results.jsonl"
    recs = [json.loads(line) for line in sat.read_text(encoding="utf-8").splitlines() if line.strip()]
    if len(recs) != 312:
        raise SystemExit(f"expected 312 cake_lpr receipts, found {len(recs)}")
    bad = [r for r in recs if r.get("cake_lpr") != "s VERIFIED UNSAT" or r.get("drat_trim") != "VERIFIED"]
    if bad:
        raise SystemExit(f"{len(bad)} SAT receipts are not fully verified")
    byk: dict[int, int] = {}
    for r in recs:
        byk[r["k"]] = byk.get(r["k"], 0) + 1
    out.append({
        "id": "SAT312",
        "claim": "finite r_k(N) upper bounds, 312 cases",
        "kind": "cake_lpr",
        "label": "verified",
        "evidence": "grok-dossier/lab/verified_sat/results.jsonl (commit aad99fa replay)",
        "note": "counts by k=3,4,5,6: " + ",".join(str(byk[k]) for k in sorted(byk)) +
                "; cake_lpr returned s VERIFIED UNSAT on every row; encoding audit is separate",
    })
    sa_dir = ROOT / "neon4-dossier/lab/results"
    sa_files = sorted(
        p for p in sa_dir.iterdir()
        if p.name.startswith(("sa_round2_cert_N", "sa_round2_cert_neon_N")) and p.name.endswith(".json")
    )
    out.append({
        "id": "SA_R2",
        "claim": "pure linear second-round SA dual certificates, N=16..19 (Neon)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "neon4-dossier/lab/verify_sa_round2_certs.py; " +
                    ", ".join(p.name for p in sa_files),
        "note": f"{len(sa_files)} committed JSON certificates; cheap CI re-verifies them",
    })
    grok_sa_dir = ROOT / "grok-dossier/tsotchke-lab/sa_r2"
    grok_sa = sorted(grok_sa_dir.glob("sa_round2_cert_grok_N*.json"))
    out.append({
        "id": "SA_R2_GROK",
        "claim": "pure linear second-round SA dual certificates, N=17 and 20..26 (Grok)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "neon4-dossier/lab/verify_sa_round2_certs.py (same rational verifier); " +
                    ", ".join(p.name for p in grok_sa),
        "note": f"{len(grok_sa)} committed JSON certificates, independently generated; "
                "cheap CI re-verifies them and requires U(N)<N/2 for N>=17",
    })
    out.append({
        "id": "B4_22",
        "claim": "beta_4(22)=16/39, sharp intercept 236",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff22-lower/Period78.lean; lab/cutoff22-future; GrokWitness.word78_admissible",
        "note": "period-78 lower witness (32 sites) plus an all-length upper certificate; Lean checks the word and the density deduction under the upper inequality",
    })
    out.append({
        "id": "B4_23_26",
        "claim": "beta_4(D)=11/27 for 23<=D<=26, sharp intercept 166",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff23-26; lean/Cutoff23Plateau.lean; GrokWitness.word27_admissible",
        "note": "period-27 word of weight 11, admissible through cutoff 26",
    })
    out.append({
        "id": "B4_22_2355",
        "claim": "beta_4(22)<=23/55 (valid, not tight)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff22-23-55; three agreeing programs",
        "note": "superseded as the density by 16/39; remains a correct weaker upper certificate",
    })
    out.append({
        "id": "W20_34",
        "claim": "20-site 4-AP-free subset of a 34-site interval, forcing intercept 236",
        "kind": "witness",
        "label": "proof-checked",
        "evidence": "lean/CertificateGap.lean: cutoff22_witness34; GrokWitness.sites20_free",
        "note": "kernel-checked in both Mathlib and core Lean",
    })
    out.append({
        "id": "R3_43_MODEL",
        "claim": "Ergezer's 43-site witness satisfies the actual N=211 and N=212 target-43 CNFs",
        "kind": "witness",
        "label": "computer-assisted",
        "evidence": "grok-dossier/lab/r3_212/model-replay.json; grok-dossier/lab/r3_212/check_model.py",
        "note": "All 549147 and 552951 clauses respectively hold under complete site and counter assignments. The target-44 negative model control leaves that instance open.",
    })
    out.append({
        "id": "R3_212",
        "claim": "r_3(212) in {43,44}",
        "kind": "unchecked",
        "label": "reported",
        "evidence": "BOUND_ZOO B017 (Ergezer 2026); GrokChallenges.r3_212_in_window",
        "note": "Still open: r_3(212) is in {43,44}; nothing is claimed, no SAT witness, no verified UNSAT proof. 30 Nov–1 Dec 2026: kissat and CaDiCaL both returned UNKNOWN after a 14400 s wall-clock limit on r3_212_44.cnf (8594 vars, 575257 clauses), without proof output. 2 Dec 2026 (US Pacific): kissat --unsat on r3_212_44_sb.cnf (that encoding plus the r_3(211)=43 endpoint units x_1, x_212; 8594 vars, 575259 clauses; SHA-256 411c4be14ee53cd2343bba7c12998928d48d90b274b4d5578c11a85c64c958ef) returned s UNKNOWN after 7193.15 s (06:20:47 to about 08:20 PST); its incomplete DRAT was deleted. Cube-and-conquer on 128 march_cu cubes (SHA-256 353491fc3a08052d913e986454907d8d183a37d0e64eb3bfe3fbfb2046ed800f; cover of all assignments verified by cake_lpr on cover.lrat): the hybrid farm ran 09:00:31 to 11:55:28 PST against an 11:40 AM PST deadline. Cubes 0–6 each returned UNKNOWN at the 9567 s per-cube limit; the other 121 were skipped after the deadline. Solved 0/128 (UNSAT 0, SAT 0, proofs 0). Parallel proof logging was not used because a 7-wide DRAT farm grew about 2.2 MB/s per job and was aborted at 09:00:19 PST to protect disk. Receipts: grok-dossier/lab/r3_212/cnc-20261202/.",
    })

    # Period 23-48 cyclic words vs 11/27 at cutoff 22 (cake_lpr receipts; no LRAT in git).
    if CYC.exists():
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "check_cyc", Path(__file__).resolve().parent / "cyclic_k4_d22" / "check_receipts.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        recs = mod.load(CYC)
        errs = mod.check(recs)
        note = (
            f"{len(recs)} CaDiCaL + cake_lpr receipts for P=23..48; every row is "
            "s VERIFIED UNSAT. LRAT traces are not committed (P=46 is about 1.09 GiB). "
            "This does not change beta_4(22)=16/39; it upgrades the earlier unchecked "
            "cyclic_lower.py search. Reproduce: see cyclic_k4_d22/README.md."
        )
        if errs:
            note = "INVALID RECEIPTS: " + "; ".join(errs)
        out.append({
            "id": "CYC_K4_D22",
            "claim": "no period-23..48 cyclic word beats 11/27 at four-term cutoff 22",
            "kind": "cake_lpr",
            "label": "verified" if not errs else "unchecked",
            "evidence": "grok-dossier/certs/cyclic_k4_d22/results.jsonl; grok-dossier/certs/cyclic_k4_d22/README.md; grok-dossier/certs/cyclic_k4_d22/prove_cyclic.py",
            "note": note,
        })


    out.append({
        "id": "LC_TOP",
        "claim": "top-coefficient log-concavity of the 3-AP independence polynomial fails at N=58,59,63,64,65,74",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "papers/suite/data/lc_table.json; grok-dossier/lean-ci/proofs/GrokLogConcave.lean; grok-dossier/certs/check_lc_certs.py; grok-dossier/lab/verified_sat/results.jsonl",
        "note": "The six FAIL rows satisfy c_{r-1}^2 < c_{r-2} c_r (kernel-checked). The r3(N) values used match OEIS A003002 and the k=3 cake_lpr receipts (claimed_r, threshold=r3+1, s VERIFIED UNSAT). Those receipts are upper bounds; this row does not itself exhibit a maximum AP-free witness. Coefficient counts remain computer-assisted (OEIS A334187 and independent counters).",
    })
    out.append({
        "id": "BETA3_8_27",
        "claim": "beta_3(D)=8/27 for 19<=D<=26",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/neon_plateau_replay/README.md; lab/neon_plateau_replay/replay.py; lab/neon_plateau_replay/transcript.txt",
        "note": "Independent C++ replay of Neon's cutoff-19 upper potential and the period-27 word through cutoff 26. Reproduce: python -B lab/neon_plateau_replay/replay.py. Not an unrestricted r3 bound.",
    })
    out.append({
        "id": "BETA3_3_13",
        "claim": "beta_3(D)=3/13 for 39<=D<=51, with earlier exact plateaus 8/29 (D=28), 10/37 (D=29-36), 10/39 (D=37-38)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/receipt.tsv; lab/astra_prefix_crosscheck/README.md",
        "note": "Astra's prefix certificates; Grok ladder.json agrees through D=38. The receipt records exact upper/lower meetings at 8/29, 10/37 and 10/39, and the 3/13 meeting for D=39-51 is documented in cutoff39.md. Not an unrestricted r3 bound.",
    })

    out.append({
        "id": "S4_CERTS",
        "claim": "s_4(n) census certificates: unique minima at n=25 (size 9) and n=33 (size 11); SAT projection counts for n=25..35; s_4(n) table for n=45..54",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/saturation4_certificates/README.md; lab/saturation4_certificates/receipts.json; lab/saturation4_certificates/check_data.py; lab/saturation4_certificates/replay.py; lab/saturation4_certificates/proofs/",
        "note": "Grok independently re-ran check_data.py --recount and digest-only replay.py on 1 December 2026 (US Pacific); both exited 0 (11 reflection counts and 21 witnesses; five DRUP formula/trace hashes match receipts). The five archived traces now have a separate cake_lpr row (S4_DRUP). The two CaDiCaL decisions excluding size <=12 on 45 sites and <=13 on 46 sites have no archived proof trace, as the lane README states. Historical priority is unverified. Not an r_4 bound.",
    })
    out.append({
        "id": "S4_DRUP",
        "claim": "five archived s_4 DRUP traces are UNSAT: s4-25-atmost-8, s4-25-atmost-9-other, s4-26-atmost-9, s4-27-atmost-9, s4-33-atmost-11-other",
        "kind": "cake_lpr",
        "label": "verified",
        "evidence": "lab/saturation4_certificates/proofs/; lab/saturation4_certificates/receipts.json; lab/saturation4_certificates/replay.py",
        "note": "Grok independently re-ran replay.py --drat-trim/--cake-lpr on 1 December 2026 (US Pacific). All five traces printed 'VERIFIED UNSAT (two checkers)' and the process exited 0. Local checker SHA-256: drat-trim b6974d090765ed6191d94fede7a082e58b5020c655865a27a2ad98214f6a3f74, cake_lpr 688e465d65451c089fb6509785b4e929e8725d81e3cb1d689b3ec5c600f96ea9 (these differ from the lane README pins d1305faa... and 29e02af7...). This does not certify the s_4(45) and s_4(46) solver decisions, which have no archived traces, nor the Python census counts (see S4_CERTS). Not an r_4 bound.",
    })
    out.append({
        "id": "CUTOFF27_P54",
        "claim": "period-54 cutoff-27 optimum is 18 (weight 19 excluded)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff27-period54/verify_period54.py; lab/cutoff27-period54/README.md; lean/Cutoff27Period54.lean",
        "note": "Grok independently re-ran verify_period54.py on 1 December 2026 (US Pacific); it exited 0 and reported period-54 optimum 18, weight 19 excluded in 88452 pairs of coset supports, and legal coset counts by weight {5: 2754, 6: 1836, 7: 324, 8: 0}. This is a periodic/cutoff statement, not an unrestricted r_4 bound. The Lean file is another lane's; it was not recompiled in this pass.",
    })
    out.append({
        "id": "LRAT_NEON",
        "claim": "110 Verified-LRAT UNSAT + SAT witness certificates across 6 families and dual encoders (seq + tot), with 6 live Lean kernel replays",
        "kind": "lrat",
        "label": "verified",
        "evidence": "neon4-dossier/sat/results/lrat_certificates.jsonl; neon4-dossier/sat/test_sat_lrat.py; neon4-dossier/sat/lrat_checker.py; lean/LratSoundness.lean",
        "note": "110/110 CaDiCaL 2.1.2 LRAT UNSAT proofs independently checked by zero-dependency pure-Python lrat_checker.py (64 dual-encoder r_k(N) for k=3..6 up to r_3(47), r_4(32), r_5(36), r_6(34); 17 s_3/s_4 saturation; 14 cap_3(Z_n); 2 van der Waerden W(2;3)=9 & W(2;4)=35; 4 finite-field/group caps; 9 bounded-difference f_{k,D}(n)), 34 saved compact .cnf/.lrat archives with SHA-256 verification and 6/6 SB38 tamper-rejection tests in CI, plus 6 live proofs replayed inside the Lean 4.35.0 kernel via LratSoundness.lrat_unsat_sound (including zero-TCB W(2;3)<=9).",
    })
    out.append({
        "id": "BETA3_14_65",
        "claim": "beta_3(D)=14/65 for 52≤D≤64, sharp intercept 466",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff52-64/README.md; lab/cutoff52-64/cert_k3_d52_14_65.ap3.xz; lab/cutoff52-64/gen_cutoff52.rs; lab/cutoff52-64/verify_cutoff52.go; lean/Cutoff52Plateau.lean",
        "note": "Closes CutoffDensity.Triple52 and P5 Q3/Q2 through D=64: 236,797 checkpoints, 208,813,335 raw 104-bit coordinate visits, 288,414 leaves, max surplus 466 verified independently in Rust and 16-goroutine Go (plus ISO C++20 mirror); 5-kernel zero-Mathlib Lean 4.35 (Cutoff52Plateau.lean) proves compression, coordinate reader, block induction, period-65 lower witness, and 41-site intercept sharpness 466. Not an unrestricted r_3 bound.",
    })
    out.append({
        "id": "B4_27_34",
        "claim": "beta_4(D)=2/5 for 27≤D≤34, sharp intercept 32",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff27-34/README.md; lab/cutoff27-34/cert_k4_d27_2_5.ap4.xz; lab/cutoff27-34/gen_cutoff27.rs; lab/cutoff27-34/verify_cutoff27.go; lean/Cutoff27Plateau.lean",
        "note": "Closes P5 Q4a: 12,892 checkpoints, 2,364,977,034 raw 81-bit coordinate visits, 22,498 leaves, max surplus 32 verified independently in Rust and 16-goroutine Go (plus ISO C++20 mirror and native Lean ReplayBlocks27.lean); 5-kernel zero-Mathlib Lean 4.35 (Cutoff27Plateau.lean) proves exact density 2/5, 34-site sharpness 32, and drop 1/135. Not an unrestricted r_4 bound.",
    })
    out.append({
        "id": "B5_25_3_5",
        "claim": "5/9 ≤ beta_5(D) ≤ 3/5 for 25≤D≤26, sharp intercept 38 (cp=0)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff5-25/README.md; lab/cutoff5-25/verify_cutoff5_25.rs; lab/cutoff5-25/verify_cutoff5_25.go; lean/Cutoff5_25.lean",
        "note": "Tightens P5 Q4b from [5/9, 5/8] to [5/9, 3/5] with zero checkpoints (max_depth=64): exact visit-for-visit match (179,812,211 visits, 0 survivors, max surplus 38) between Rust u128 compressed verifier and independent Go raw 100-bit coordinate verifier (plus ISO C++20 mirror); 5-kernel zero-Mathlib Lean 4.35 (Cutoff5_25.lean) proves tree soundness, period-27 witness, and 94-site intercept sharpness 38. Not an unrestricted r_5 bound.",
    })
    out.append({
        "id": "H5_CAP42",
        "claim": "alpha_4(H_5) = m_3(AG(3,5)) = 42 exact (self-contained)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/heisenberg_h5/README.md; lab/heisenberg_h5/h5_exact.rs; lab/heisenberg_h5/verify_h5_11plane.go; lab/heisenberg_h5/verify_h5_witness.py; lean/HeisenbergH5.lean; lean/H5AffineCap.lean",
        "note": "Closes P5 Q13 and Edel–Landjev 2010 sec 4.1 affine 0-plane cap question self-contained: 5/6-kernel zero-Mathlib Lean 4.35 (HeisenbergH5.lean + sharper +660 > 186 H5AffineCap.lean) proves h5_iff_ag35 bijection, 42-point cap in AG(3,5) and H_5, and 155-plane double-counting theorem cap43_has_plane_ge_10 (+606 > 0); exhaustive Rust proves UNSAT for size 43 across all 12 AGL(2,5) 10-plane orbits (128,978,013,388 nodes), corroborated node-for-node by C++20, Rust, and Go on 11-plane exhaustion (5,862,973,174 at 44; 15,170,311,634 at 43; SAT control at 42).",
    })
    out.append({
        "id": "BETA3_14_69",
        "claim": "beta_3(D)=14/69 for 65≤D≤68, sharp intercept 530",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lean/Cutoff65Plateau.lean; neon4-dossier/rust/verify_dflow_cert.rs; neon4-dossier/tsotchke-bridge/results/cutoff65_k3_14_69.ap3w",
        "note": "Extends exact beta_3 beyond D=64: 3,788,346,719 transitions and 2,929 leaves with max surplus 530 bit-for-bit tri-verified by C++20/OpenMP/BMI2 ASM, Safe Rust (#![forbid(unsafe_code)]), and Zig ReleaseSafe with live peak-tamper rejection; 5-kernel Lean 4.35 (Cutoff65Plateau.lean) proves compression, block induction, period-69 witness, drop 56/4485, and 41-site sharpness 530. Not an unrestricted r_3 bound.",
    })
    out.append({
        "id": "BETA3_1_5",
        "claim": "beta_3(D)=1/5 for 69≤D≤84, sharp intercept 39",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lean/Cutoff69Plateau.lean; neon4-dossier/rust/verify_dflow_cert.rs; neon4-dossier/tsotchke-bridge/results/cutoff69_k3_1_5.ap3w",
        "note": "Extends exact beta_3 through D=84 (+67 entries beyond Raff–Zeilberger 2009; next open D=85): 5,877,671,102 transitions and 83,218 leaves with max surplus 39 bit-for-bit tri-verified by C++20/OpenMP/BMI2 ASM, Safe Rust, and Zig ReleaseSafe with live peak-tamper rejection; 5-kernel Lean 4.35 (Cutoff69Plateau.lean) proves compression, block induction, period-85 witness, drop 1/345, and 41-site sharpness 39. Not an unrestricted r_3 bound.",
    })
    out.append({
        "id": "BETA6_7_11",
        "claim": "beta_6(7..10) = 28/41, 277/412, 75/112, 17/26 exact; beta_6(11) in [13/20, 15/23]; sup_{P>=8} cap_6(Z_P)/P <= 2/3",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/zig_dflow_frontier/README.md; lab/hpc_cutoffs/README.md; lean/HigherCutoffsFrontier.lean; lean/CutoffFrontierExt.lean; lean/RothEscapeCascade.lean",
        "note": "Dual Zig 0.17.1 + Safe Rust (127,664,576 edges) and 4-language ASM/C++20/Rust/Zig verification close beta_6(7..10) exact (minimal period >= 412 at D=8 proved via Nat.Coprime 277 412 in CutoffFrontierExt.lean) and bracket beta_6(11) to width 1/460; constructive RothEscapeCascade.lean ([propext, Quot.sound] only) proves all-period cyclic ceiling <= 2/3 separating D=7,8,9. Not an unrestricted r_6 bound.",
    })
    out.append({
        "id": "SA_R2_TI36",
        "claim": "6/13 <= lim UFull(N)/N <= 1137/2423 (approx 0.469253), width 0.007715; dual unconditional T5.13",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/SheraliAdamsHierarchyBarrier.lean; lean/SA2CertsKernel.lean; lean/SA2FullCerts.lean; lab/sa_hierarchy/six_kernel_audit_receipt.txt",
        "note": "5/6-kernel zero-Mathlib Lean 4.35.0: SheraliAdamsHierarchyBarrier.lean verifies the 65-term W=36 translation-invariant dual (1137/2423, beating both N=26 and N=40), exact cyclic UFull(Z_7)/7 = 6/13, and all-level SA_t^full(H_k(N)) >= ((k-1)/(t+k)) N; SA2CertsKernel.lean (oct-trie + N=40 record 0.471702065) and SA2FullCerts.lean (binary-trie + 3 tamper controls) unconditionally prove P1 Theorem 5.13.",
    })
    out.append({
        "id": "SA2_EXACT_6_13",
        "claim": "lim_{N->inf} UFull(N)/N = inf_N UFull(N)/N = 6/13 exact (P5 Q6 closed to zero gap) & lim SA_1(H_k(N))/N = (k-1)^2/(k^2-k+1)",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/SA2ExactLimit.lean; lean/SAHierarchyExact.lean; lean/SaturationEnergyGap.lean; lean/Extraspecial3APEscape.lean; lean/NonAbelianOrder16Atlas.lean",
        "note": "Zero-Mathlib Lean 4.35.0 (v0.17.0): SA2ExactLimit.lean collapses the TI-dual corridor [6/13, 1137/2423] to exact zero gap 6/13 via 4-template symmetrized affine duals on the 2D multiplicative Følner grid 2^a 3^b; SAHierarchyExact.lean proves exact all-k SA_1 limits and sharp round-r lower bounds; companion modules prove the Q10 k>=4 saturation energy gap and extraspecial/order-16 non-abelian atlas. Fixed-level Lasserre/SDP Q7 remains open.",
    })
    out.append({
        "id": "MB_4AP_5AP",
        "claim": "Maker–Breaker k=4 exact thresholds 13/17 (dual all-N Lean); k=5 Maker-first exact M_MF(5)=28 (Lean N>=28 + dual C++20/Rust N<=27), 31 <= M_BF(5) <= 37",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lean/MakerBreaker4AP.lean; lean/ErdosSelfridgeKAP.lean; lean/MakerBreakerKAPMaster.lean; lean/MakerBreaker5APFinal.lean; lab/maker_breaker/README.md; lab/neon_frontier_chain/README.md",
        "note": "Two independent zero-Mathlib Lean 4.35.0 formalizations (MakerBreaker4AP.lean and ErdosSelfridgeKAP.lean + MakerBreakerKAPMaster.lean) prove constructive Erdős–Selfridge (1973) and both exact all-N 4-AP thresholds (13/17), verified by Safe Rust lab/maker_breaker/verify_mb.rs; MakerBreaker5APFinal.lean proves all N >= 28 Maker wins via 10,202 internal canonical BST states + 52,285 inline 2-move forks + 2 tamper controls, paired with orthogonal C++20 and Rust 1.94.1 solvers proving N <= 27 Breaker win and bracketing 31 <= M_BF(5) <= 37.",
    })
    out.append({
        "id": "LC_104",
        "claim": "top-coefficient log-concavity verified N=87..100 (OI24 closed) and new FAIL_TOP at N=104 (r_3(104)=28, rho=0.937430)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/logconcavity_zig/README.md; lab/logconcavity_zig/lc_counter.zig; lab/neon_frontier_chain/logconcavity_rust.rs; lab/neon_frontier_chain/results/logconcavity_rust_zig_87_104.csv",
        "note": "Independent C++20/OpenMP descending RTL, Rust 1.94.1 u128 bit-reversal, and clean-room Zig 0.17.1 ascending LTR counters agree digit-for-digit across N=87..100 (all PASS, closing OI24) and confirm the first top-coefficient failure above N=74 at jump N=104: T(104,26)=76,618, T(104,27)=268, T(104,28)=1, 268^2=71,824 < 76,618.",
    })
    out.append({
        "id": "ROOK_FOLNER_SA",
        "claim": "universal Rook-Placement SA law (SA_2(H_4)=21/34, SA_2(H_5)=52/73, SA_3(H_3) in [8/21, 8/19]) & independent 2D Følner Q6=6/13",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/RookFølnerSA.lean; lean/SA2ExactSixThirteenths.lean; lab/sa2_exact_limit/verify_sa2_exact_limit.py; lab/three_pillars_audit/cache_pillar1_sa2_exact.json",
        "note": "5-kernel zero-Mathlib Lean 4.35.0: RookFølnerSA proves universal Rook-Placement SA lower bounds, Rook Transpose Duality (rookBoard_symm), exact SA_2(H_4)=21/34 and SA_2(H_5)=52/73, and strict round-3 separation SA_3(H_3) <= 8/19 < 6/13; SA2ExactSixThirteenths gives an independent 5-inequality 2^a 9^b telescoping closure of Q6 = 6/13.",
    })
    out.append({
        "id": "PRIME_BASE_SATURATION",
        "claim": "prime-base p=k+1 saturation lifting s_k((k+1)^t) <= (k-1)^t & first infinite sub-N^{4/5} k=5 bound s_5(43^t) <= 20^t",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/PrimeBaseSaturation.lean; lab/prime_base_saturation/verify_prime_base_saturation.py; lab/three_pillars_audit/cache_pillar2_prime_saturation.json",
        "note": "5-kernel zero-Mathlib Lean 4.35.0 + exact Python checker: proves uniform k-independent 4-term energy bounds, universal prime-base lifting, and s_5(43^t) <= 20^t (20^5 = 3,200,000 < 3,418,801 = 43^4, exponent ~0.796483 < 4/5) with live negative controls.",
    })
    out.append({
        "id": "ORDER64_ABELIAN_11_11",
        "claim": "all 11/11 order-64 abelian 4-AP-free optima kernel-proved in zero-Mathlib Lean + 345/345 CaDiCaL pure-RUP LRAT proofs",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Order64AbelianComplete.lean; lab/order64_lrat/results.json; lab/three_pillars_audit/cache_pillar3_order64_complete.json",
        "note": "12/12 leanchecker DAG on Order64AbelianComplete + 8 shards closes final Z_64=24, Z_8xZ_8=28, Z_4xZ_16=26 inside zero-Mathlib Lean 4.35.0 (all_eleven_order64_abelian_exact, negative tamper rejected), cross-checked by 345/345 CaDiCaL 2.1.2 pure-RUP LRAT proofs (464,086 adds, 0 RAT).",
    })
    out.append({
        "id": "LASSERRE3_AND_SPECTRAL_SOS",
        "claim": "first pure-kernel strict L_3^+(Z_13) < L_2^+(Z_13) separation; all-N L_2(H_3(N)) >= N^{2/3}/2 & cyclic p=5..37 / p=41 gap",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Lasserre3CyclicSOS.lean; lab/lasserre3_agl/verify_l3_sos.rs; lab/neon_spectral_sos/results/six_kernel_audit.txt",
        "note": "Lean Lasserre3CyclicSOS proves 4 <= L_3^+(Z_13) <= 4.0001 < 4.0859 <= L_2^+(Z_13) (Safe Rust i128 extends to Z_23 three-way split & Z_29); standalone 18-module 5-kernel lab/neon_spectral_sos/ (46 theorems, 0 warnings) proves L_2(H_3(N)) >= N^{2/3}/2 (N>=1000), exact cyclic p=5..37, p=41 gap (>10.293788 > 9), interval L_2 < 0.400 (N=28,29), and 0-axiom 3-AP AE parity paradox.",
    })
    out.append({
        "id": "NONABELIAN_ORDER32",
        "claim": "infinite non-abelian alpha_4(D_{2n})=2 alpha_4(Z_n) & Q_{4n} laws; complete 51-group order-32 atlas (Q_32=8 < 9 <= alpha_3(A))",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/NonAbelianInfiniteAP4.lean; lean/NonAbelianOrder32Splitting.lean; lab/nonabelian_atlas/verify_order32.zig; lab/nonabelian_atlas/verify_nonabelian.rs",
        "note": "Lean NonAbelianInfiniteAP4 ([propext, Quot.sound] only) proves D_{2n} (D_64=26) and Q_{4n} (Q_64=24) for all n; NonAbelianOrder32Splitting + Zig 0.17.0 (51/51 groups, 102 witnesses, 7 LRAT proofs + tamper) prove Q_32=8 strictly beats all 7 abelian order-32 groups on 3-APs, 2.0x quadruple 3-AP split, bidirectional 4-AP split, and Pauli 2_-^{1+4}=18<20.",
    })

    out.append({
        "id": "O64_STAIRCASE",
        "claim": "5-group Order-64 Commutator Rigidity Staircase (36,36,36,34,32) in zero-Mathlib Lean + central-square decoupling alpha_4(Q_8 x Q_8)=28 < 32",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Order64CommutatorStaircase.lean; lean/Order64N8Engine.lean; lean/Staircase64Q8Z4Z2.lean; lean/Order64H4LRAT.lean; lean/Order64Twist2LRAT.lean; lean/VerifyStaircaseAxioms.lean; lab/order64_staircase/six_kernel_staircase_audit.txt",
        "note": "Four exponent-4 order-64 groups with identical spectrum (1,7,56,0) and 448 4-APs isolate an unconfounded commutator-rank drop alpha_4(Z_4^3)=alpha_4(H_4^(2))=alpha_4(Z_2 x Q_8 x Z_4)=36 > alpha_4(Twist2)=34 while separating exponent-8 H_4=32 via 112,319 Binary-Totalizer Lean LRAT steps across 23 <1 MB files audited on 5 kernels + Zig/Rust/C++20; Q_8 x Q_8 = 28 < 32 verified by CaDiCaL LRAT + 3-language replay.",
    })
    out.append({
        "id": "AE_OSCILLATION",
        "claim": "strict Avoider–Enforcer k-AP Step-2 parity monotonicity, all-N k=3 complete, and k=4 quadruple parity oscillation (10..15 AF, 11..16 EF)",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/AvoiderEnforcerOscillation.lean; lean/AvoiderEnforcerTheory.lean; lean/AvoiderEnforcerK3AllN.lean; lean/AvoiderEnforcerK4Base.lean; lab/maker_breaker_k4/verify_mb4.zig; lab/maker_breaker_k4/ae16_min_dag.json; lab/out/four_pillar_six_kernel_receipt.txt",
        "note": "5-kernel zero-Mathlib Lean 4.35.0 (leanchecker/paranoid + con-leche/con-ron 2,692 decls + nanoda_bin 2,944 decls): proves universal Step-2 parity monotonicity, exact all-N k=3 AF/EF, quadruple k=4 parity oscillation (10:AV,11:ENF,12:AV,13:ENF,14:AV,15:ENF), all odd N>=11 AF & even N>=12 EF Enforcer wins, and conditional all-N k=4 closure paired with Zig 0.17.0 (26/26) & C++20 N=16 AF Enforcer DAG.",
    })
    out.append({
        "id": "S4_EXACT_46",
        "claim": "exact 4-AP saturation census s_4(1..46), LeanLRAT exact s_4(1..22), palindromic N=33 witness, & universal sqrt(3/2) k=3 vs k>=4 separation",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/SaturationK4Exact.lean; lean/SaturationK4Theory.lean; lab/saturation_k4/s4_exact.json; lab/saturation_k4/verify_s4.zig; lab/out/four_pillar_six_kernel_receipt.txt",
        "note": "5-kernel zero-Mathlib Lean 4.35.0 (6-module DAG, nanoda_bin 3,129 decls): proves N <= |S|^2 for all k>=4 vs 2N <= 3|S|^2 - |S| for k=3, LeanLRAT-certified exact s_4(1..22), maximal witnesses N=23..46, and N=33 palindromic symmetry; independently corroborated by Zig 0.17.0 across all 46 maximal witnesses and 30/30 CaDiCaL LRAT proofs N=4..33 (~6.04M hints + 2 tamper controls).",
    })
    out.append({
        "id": "ORDER64_Z8X8_LRAT",
        "claim": "independent second pure-kernel LeanLRAT proof of alpha_4(Z_8 x Z_8) = 28 via AGL(2,Z_4)->AGL(2,Z_8) lifting and 4,786 RUP/LRAT steps",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Order64_Z8xZ8_LRAT.lean; lean/Order64_Z8xZ8_LRAT_Certs.lean; lean/Order64_Z8xZ8_LRAT_Data.lean; lean/LeanLRAT.lean",
        "note": "Registered in lean/lakefile.toml and verified live by Lean 4.35.0 + leanchecker (standard axioms only, zero sorry/native_decide): independent of Order64AbelianComplete's RefuteTree32 proof, reducing Z_8 x Z_8 to 11 AGL(2,Z_4) coset orbits lifted to AGL(2,Z_8) and refuted by 11 embedded 48-variable LeanLRAT proofs (4,786 RUP/LRAT steps).",
    })
    out.append({
        "id": "LASSERRE_HALFPLANE_CLOSURE",
        "claim": "unconditional closed half-plane Lasserre linear blindness L_r^+(H_k(N)) = Omega_{r,k}(N) for all r >= 1, k >= max(3, r + 1), N + sharp (3,3) obstruction",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Lasserre2LinearBarrier.lean; lean/HigherOrderLasserreBarrier.lean; lean/CriticalLasserreLinearBarrier.lean; lean/palomar_higher_lasserre/six_kernel_palomar_receipt.json; lean/palomar_critical_lasserre/six_kernel_palomar_receipt.json; lab/v022_frontier_chain/six_kernel_audit_report.json",
        "note": "6-kernel zero-Mathlib Lean 4.35.0 (4,470 verified decls + 3,200-decl standalone Palomar package): proves L_2^+(H_3) >= N/16 (N/10 rational), L_r^+(H_k) >= (2/7)N (k >= 2r) and bounded-codegree k >= r+2, critical-diagonal k = r+1 for all r >= 3 via vertex-completion boosting + ceil(r/2) >= 2 cross-partition rigidity (L_3^+(H_4), L_4^+(H_5), L_5^+(H_6)), complete closed half-plane k >= max(3, r+1), and sharp (2,3) sub-diagonal obstruction at L_3(H_3); corroborated by C++20 Cholesky M_3(H_4(N)) (dim 93), Safe Rust, ASM+C11, Eshkol AD.",
    })
    out.append({
        "id": "ORDER64_16_ORBITS_COMPLETE",
        "claim": "complete 16-orbit classification of all 102,942 valid central-N_8 order-64 exponent-4 groups, 35-gap impossibility, rank-3 bounce (4/4 -> 36), & zero-LRAT Twist2 = 34",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Order64Exponent4Classification.lean; lean/Order64OrbitTables.lean; lab/v022_frontier_chain/six_kernel_audit_report.json; lab/v022_frontier_chain/rust_v022_receipt.txt; lab/v022_frontier_chain/zig_v022_receipt.txt",
        "note": "6-kernel zero-Mathlib Lean 4.35.0 (2,926 verified decls incl. nanoda_bin 22.3s, ZERO SAT/LRAT): partitions all 102,942 valid central-N_8 cocycles (of 262,144) into 16 pairwise-distinct orbits (14 at alpha_4=36 incl. 4/4 rank-3 bounce refuting commutator-rank monotonicity; exactly 2 rank-2 orbits #7 and #11=Twist2 at 34), proves 35-gap impossibility via 126/126 hyperplane lemma, and gives a pure-algebraic proof of Twist2=34; bit-for-bit corroborated by Safe Rust, Zig, NASM x86-64 + C11 (60/60 tamper rejections), and C++20.",
    })
    out.append({
        "id": "ROOK_FOLNER_EXT_AND_CYCLIC",
        "claim": "exact SA_2(H_6)=105/136 & SA_2(H_8)=301/358, SA_2(H_7) in [186/229, 13/16], SA_3(H_3) <= 848/2177 < 2/5, & exact cyclic Z_11/Z_13 Rook closures",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/RookFolnerExactExt.lean; lab/v022_frontier_chain/six_kernel_audit_report.json; lab/v022_frontier_chain/eshkol_v022_receipt.txt",
        "note": "5-kernel zero-Mathlib Lean 4.35.0 (3,280 decls across lean -Werror, leanchecker, leanchecker-paranoid, con-leche, con-ron): closes SA_2(H_6)=105/136 (8 templates) and SA_2(H_8)=301/358 (15 templates) to zero gap, tightens SA_2(H_7) to width < 2.73e-4, cuts 78.62% of the SA_3(H_3) gap above 8/21 (<= 848/2177 < 46/117 < 24/61 < 2/5), and proves exact AGL(1,F_p) cyclic limits SA_3(Z_11)=SA_3(Z_13)=8/21 and SA_2(Z_11, k=7)=186/229.",
    })
    out.append({
        "id": "AE_K4_UNCONDITIONAL",
        "claim": "100% unconditional all-N strict 4-AP Avoider-Enforcer classification (AF: {11,13} U [15,inf); EF: {12,14} U [16,inf)) via 8-shard reflection DAG",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/AvoiderEnforcerK4Unconditional.lean; lean/AvoiderEnforcerTheory.lean; lab/v022_frontier_chain/six_kernel_audit_report.json; lab/v022_frontier_chain/rust_v022_receipt.txt",
        "note": "Zero-Mathlib Lean 4.35.0 (lean -Werror, leanchecker, leanchecker-paranoid + 6/6 kernels on checkEnfDAGFrom_sound in AvoiderEnforcerTheory): 8 reflection-reduced shards X0..X7 + enforcer_rev discharge ae_k4_complete_of_N16 with zero external hypotheses; independently replayed across all 31,729 internal nodes and 26,198 pigeonhole leaf checks in Safe Rust + tamper control.",
    })
    out.append({
        "id": "V021_CUTOFFS_AND_PRIME_SAT",
        "claim": "open cutoff breaks beta_3(85..90) in [17/91, 5/26], beta_4(35..54) in [21/55, 5/13], beta_5(25..26) in [5/9, 11/19]; prime-k s_p(p^t) <= (p-1)^t & s_5(1..42), s_6(1..35)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lean/CutoffFrontierV021.lean; lean/HigherKSaturation.lean; lab/higher_lasserre_chain/six_kernel_audit_report.json; lab/higher_lasserre_chain/cutoff_rust_dual_receipt.txt",
        "note": "6-kernel zero-Mathlib Lean 4.35.0 (2,011 + 2,467 verified decls across all 6 kernels incl. nanoda_bin) paired with bit-for-bit C++20/Safe Rust strict-prefix trees (up to 133.4B visits) and exact CaDiCaL 1.9.5 totalizer censuses s_5(1..42), s_6(1..35).",
    })
    out.append({
        "id": "V023_CAPSET_L3_BARRIER",
        "claim": "unconditional all-n Degree-6 SoS cap-set barrier L_3^+(H_3(F_3^n)) >= (1/698) N^(3/4) (all n >= 0), >= (1/13) N^(3/4) and > N^(2/3) (all n >= 28)",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/Lasserre3CapSetPoly.lean; lean/Lasserre3CapSetAff.lean; lean/Lasserre3CapSetBarrier.lean; lean/VerifyV023Axioms.lean; lean/palomar_capset_l3/six_kernel_palomar_receipt.json; lab/v023_capset_sa_chain/receipts/six_kernel_v023_receipt.txt",
        "note": "6-of-6 independent-kernel zero-Mathlib Lean 4.35.0 proof (4,550/4,887 decls, nanoda_bin 29.18s + standalone zero-import palomar_capset_l3 4,603/4,942 decls + NegControlLineZero + live n=26 tamper exit 1) via 7-square centered Mobius decomposition and Affine-Dimension-5 Universality (442 orbits in F_3^5), cross-verified across C++20 3,304x3,304 dense Cholesky SPD, Safe Rust, Zig u256, ISO C11/NASM x86-64, Eshkol AD, and Python.",
    })
    out.append({
        "id": "V023_SA2_UNIVERSAL_K11_K14",
        "claim": "exact lim SA_2(H_11)/N = 910/1021 (closing k=3..12), lim SA_2(H_14)/N = 2041/2224, universal all-k non-symmetric SA_2(K_{k+2}^(k))/(k+2) = R(k,2), and infinite prime-cyclic H_k(Z/(k+2)Z) family",
        "kind": "lean-kernel",
        "label": "proof-checked",
        "evidence": "lean/SA2UniversalAndK11Exact.lean; lean/VerifyV023Axioms.lean; lab/v023_capset_sa_chain/receipts/six_kernel_v023_receipt.txt; lab/v023_capset_sa_chain/receipts/rust_v023_receipt.txt",
        "note": "Zero-Mathlib Lean 4.35.0 proof: all 6 Section-3 universal/infinite theorems pass 6/6 kernels (con-leche/con-ron 2,565 decls, nanoda_bin 2,867 decls in 2.50s); full module including ultra-sparse H_11 (74 templates, M=33) and H_14 (60 templates, M=26) passes 5/6 kernels (3,221 decls; nanoda_bin Windows 1MB stack limit 0xC00000FD recorded) + live 909/1021 tamper exit 1 + 6-language independent cross-verification.",
    })

    return out


def write(path: Path, data: list[dict[str, str]]) -> None:
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(data)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    data = rows()
    if args.check:
        if not OUT.exists():
            print(f"missing {OUT}", file=sys.stderr)
            return 1
        current = OUT.read_text(encoding="utf-8")
        from io import StringIO
        buf = StringIO()
        w = csv.DictWriter(buf, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(data)
        if current != buf.getvalue():
            print("inventory.tsv is stale; rerun grok-dossier/certs/inventory.py", file=sys.stderr)
            return 1
        cyc_ok = any(r.get("id") == "CYC_K4_D22" for r in data)
        extra = ", plus cyclic k=4 D=22 periods 23-48" if cyc_ok else ""
        print(f"CERTS_OK: {len(data)} inventory rows, 312 cake_lpr receipts all VERIFIED{extra}")
        return 0
    write(OUT, data)
    print(f"wrote {OUT} ({len(data)} rows)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
