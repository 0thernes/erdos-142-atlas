# M03: quadratic reset-length barrier, cell bridge, and all-band reduction

25 December 2026. No priority, publication, or closure claim.

## Outcome
- Analytic example: for every odd prime p >=65537, a degree-2, one-slot polynomial patch with bounded Lipschitz constant <5 and full-slice positive score >1/32 can force **every** ordinary AP with mean >1/2 to have length <4 sqrt(p(3+2 log p)). This rules out any general p^(1/2+epsilon) reset guarantee under the bare arbitrary bounded-f scored-patch hypotheses; it neither refutes the existing reset theorem nor treats AP-free indicators. The stronger single-log strategy must retain structured cells or exploit additional AP-free hypotheses.
- Exact p=65537 finite test: max length 270, witness a=0,d=128,signed sum 3488. C++ search scanned 15,859,954 points; independent Python prefix-min verifier checked 7,921,144 eligible endpoints, 242 possible steps, and 255 trial divisors. The threshold cell w>=8193 retains 16,653 points with mean 911285/1218048. Strict witness, step restriction and abstract prefix certificate Lean checked. Large upper bound is external exact code; analytic proof is not end-to-end Lean.
- Lean ResetBridge.lean: generic signed discrete layer-cake selection and cardinality bound; 14 named axiom reports standard only; fresh kernel exit0. For f,w in [0,1], score E[(f-b)w]>=sigma>0 implies one cell of size >=sigma/(1-b)*N and relative density >=b+sigma*N/|cell|. This is actual reusable machinery, not relative 4-AP mixing. 
- Lean BandTargets.lean: exact all-band cutoff T_q=2^(2^(2(q+1)+1)), q1..4 = 2^32, 2^128, 2^512, 2^2048. Conditional block-surplus bridge and strict band density; 8 named axiom reports standard only, fresh kernel exit0. One harmless unused-premise lint warning in block_surplus. The target is satisfied for N<T_q, so only N>=T_q must be excluded.
- q=2: verified 119 source lower witnesses from OEIS A003003, four elementary cases, plus 32 padded witnesses. All 202,878 AP checks passed. For every block length 1..155, 3*r4(m)>m; a q=2 cap <=m/3 cannot exist there. The q=2 band remains open. 
- Uniform tail reduction: any concrete C,c>0 with r4(N)<=C*N/(log N)^c implies all q>=max(1,ceil(4/(c log2)^2),ceil(2 max(0,log C)/(c log2))) are closed (provided the applicable N0 <=T_q). See paper proof. Explicit C,c extraction necessary; not yet a numeric tail certification. This is not a record asymptotic improvement.

## Reproduction
Run on pinned Lean 4.35.0, no Mathlib.
```powershell
lean -o ResetBridge.olean ResetBridge.lean
lean -o BandTargets.olean BandTargets.lean
$env:LEAN_PATH=(Get-Location).Path
leanchecker --fresh ResetBridge
leanchecker --fresh BandTargets
g++ -O3 -std=c++20 search.cpp -o reset-search.exe
.\reset-search.exe
py -3.12 -X utf8 independent.py
py -3.12 -X utf8 check-q2-blocks.py
tectonic --keep-logs M03-Reset-Barrier.tex
```
The search JSON is UTF-8 or BOM-safe. Independent checker regenerates weights and checks source JSON then writes its own exact receipt. All three external source snapshots are byte-identical to Git blobs at adc7f1241b42e322a6451854ab7e4b4c146bf78a; source-checkpoint.json binds the SHA-256 and Git blob hashes. The publicly available lower-witness data is credited to its listed authors: https://oeis.org/A003003/a003003.txt . Pinned proof-source files are evidence, not a claim of fresh external Lean replay. The previous hybrid q=1 certificate is unchanged. No claim of peer review or priority.

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
