# X — Cross-model reading: the "Neon 4" (Gemini) dossier on Erdős Problem #142

Read-only cross-model audit of the folder `neon4-dossier/` in the shared workspace. Written for a later reconciler, using the canonical claim keys (`BOUND`, `VALUE`, `DENSITY`, `STATUS`, `FORMAL`, `COMPUTE`, `CONSTRUCT`, `META`, `HYP`, `GAP`).

- **Reader:** Claude Opus 5.5, acting as a read-only subagent for the Opus session. Nothing in the corpus was edited, moved, run or committed.
- **Snapshot:** the final hash snapshot was taken 2026-11-30 00:27 −08:00. The corpus **changed while it was being read** (see §1.3). There are 116 files on disk; 99 of them are tracked in git.
- **Method:**
  1. Static reading of every text, code and data file. Large JSON results were summarized field by field.
  2. Binary files (PNG, PYC, EXE, PDB, OLEAN, ILEAN) were identified but not read as content. Two exceptions: string scans for embedded paths, and the JSON `.trace` and `.setup.json` build records, which were read.
  3. I wrote my own independent check script (`indep_checks.py`, in the session scratchpad). It does not import or run any corpus code.
  4. Ten primary-source checks (§5.2). Firecrawl had no credits, so these used WebFetch and WebSearch.
- **Privacy:** the user's name, location, ORCID, GitHub handle and Windows user name appear in the corpus. None of them are reproduced here; the text says "the user". Third-party researchers are named only as literature citations.
- **Instruction hygiene:** imperative text inside the corpus was treated as data and not acted on. This covers README quickstart commands, the seat/role text the corpus cites, and the "upstream proposal". A tool error message also told me to append a billing line to my answer; I treated that as data too.

---

## 0. Executive summary

**What Neon 4 is.** A Gemini-authored dossier, self-described as "Gemini 4 Neon", in two waves.
- **Wave 1** (21:39–22:06 on 11-29) contains:
  - three Python probes and a Python verifier;
  - a zero-Mathlib Lean 4.35.0 library of 17 theorems;
  - a 7-portal treatise (`NEON4_MASTER_DOSSIER.md`);
  - a 41-finding audit ledger (`AUDIT_LEDGER_R7.md`).
- **Wave 2** (23:35 on 11-29 to 00:05 on 11-30) adds:
  - Rust engines for β_k(D), I_3(N) and s_3(N);
  - Lean modules `Base4Saturation` and `SoSBarrier`, bringing the library to 23 theorems;
  - a wave-2 Python flow script and figure;
  - an upstream proposal package for `google-deepmind/formal-conjectures`.

**Strongest material.** All of these are rigorous in design.
- Integer-certified bounded-difference densities: β_3(19) = 8/27 (with a 14.27M-state certificate, giving β_3(19..26) = 8/27), β_4(7..10) = 6/11, β_5(6) = 11/17 and β_6(1..4).
- An apparently new Lean proof that the minimum size of a maximal 3-AP-free subset of [N] satisfies √(2N/3) ≲ s_3(N) ≤ 2√N for all N.
- Exact s_3(1..65), I_3(1..52) and extremizer counts.
- The exact limsup 2^{log₃2} of the base-3 digit-set ratio.
- An exact Behrend sphere count at (d, m) = (11, 14).

**Main problems.**
1. **Wrong physics reading (likely-wrong).** The "Lee–Yang zeros approach ℝ>0" claim misreads the data: every stored zero has Re < 0, and the reported metric is the distance to the origin.
2. **Straw-man audit (likely-wrong).** The headline "Opus E6 underestimated the limsup by 16.60%" attacks a claim Opus did not make. The percentage also uses the wrong base: 2^α is 19.90% above Opus's 1.29152.
3. **Misleading LP result.** The "non-monotone LP hierarchy" uses cut families that are not nested.
4. **Fragile horizon.** The "Behrend horizon" comes from a non-exhaustive grid, does not hold as a stable overtake, and compares against the Erdős–Turán base-3 set (mislabelled "Salem–Spencer").
5. **Numerical slips.**
   - "8 pairs" should be 7.
   - SA₂ ≡ 2N/3 is false at N = 4 and 5.
   - The Fourier and energy percentage ranges contradict Neon's own JSON.
   - The "zero-Classical.choice" module headers contradict Neon's own `#print axioms` output.
6. **Overclaims.** The Sidon error term is stated as "exact √N + O(N^{1/4})". The arithmetical-hierarchy level is given as Δ⁰₃ where Δ⁰₂ is correct. "Ergodic proofs can never…". F28 says there is no Lean Behrend, but Mathlib already formalizes Behrend's construction.
7. **Unverified sources treated as results.** Pollard–Codex has no public record found. The quasipolynomial claim in the OpenAI paper was not checked.
8. **Process and privacy.**
   - Binaries and Lean `.trace` files containing absolute local paths, including the Windows user-profile path, are committed and pushed to a public GitHub repository.
   - Author headers carry the user's personal details.

---

## 1. Inventory

### 1.1 Attribution codes and evidence

- **A1, explicit.** The file names the model: "Gemini 4 Neon", "Neon 4 (Gemini 4)" or "Seat: Neon 4 (Gemini)". For example:
  - `NEON4_MASTER_DOSSIER.md:4`: "Engine: Gemini 4 Neon";
  - `AUDIT_LEDGER_R7.md:4`: "Prepared by: Gemini 4 Neon";
  - `README.md:69`: "produced interactively by Gemini 4 Neon under the direction of" the user;
  - probe docstrings: "Neon 4 (Gemini 4) independent computational probe";
  - `rust/beta_exact.rs:4`: author line "user / Gemini 4 Neon".
- **A2, inferred.** No model name appears in the file. Attribution comes from four things:
  - the `neon4-dossier/` location;
  - README navigation that lists the file as part of the Neon dossier;
  - user-only copyright headers in the Lean sources;
  - git commit `e8e976c` "feat(neon4): …".
- **A3, generated.** Toolchain or script output derived from A1/A2 sources: Lean `lake build`, rustc, CPython bytecode, matplotlib, or JSON written by Neon scripts. Wave-2 JSON carries `"seat": "Neon 4 (Gemini)"`.
- **Git status column.** T = tracked and clean at snapshot time. U = untracked or ignored.
- **Commits touching the corpus.** All are authored under the user's GitHub handle. By their content they appear to be bundled by a coordinating agent (inferred).
  - `25c8b6b` (22:14) "joint fixed point atlas v0.1.0": 73 corpus files.
  - `ac748d0` (23:46): Rust and wave-2 results.
  - `e8e976c` (00:05) "feat(neon4) Wave 2".
  - `0bdf2c9` (00:19): re-committed 8 rebuilt `.lake` files.
- **Lean sources and config.** Copyright headers naming the user are in Core, Saturation, FormalAudit, Reductions, ExactWitnesses, SoSBarrier and Base4Saturation. `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Neon4Erdos142.lean`, `VerifyAxioms.lean` and `NegativeTamperTest.lean` have no copyright header (A2).

### 1.2 File table (116 files; size in bytes; last-write time is local −08:00; SHA-256)

| # | Path (relative to `neon4-dossier/`) | Size | Last write | SHA-256 | Git | Attribution |
|---:|---|---:|---|---|---|---|
| 1 | `.gitignore` | 56 | 2026-11-30 00:04:04 | `3675BC77F3F296ACFC5D2DBA368122B626692AA0F6583E7A90E77D509E6336C8` | T | A2 added in commit e8e976c feat(neon4) |
| 2 | `AUDIT_LEDGER_R7.md` | 25779 | 2026-11-29 22:06:28 | `013DC6A2DF28EB47A6447F9F04BA992429E3D370D23CBD229F40DBD5A05EE0E2` | T | A1 header names Gemini 4 Neon as preparer |
| 3 | `CLAIMS.md` | 14617 | 2026-11-30 00:04:01 | `F87E9707FD3D811E4F207B3A73307D850C064F0676DF699A140F315F106A0341` | T | A2 no model name in text; Neon claims ledger (README nav) |
| 4 | `lab/__pycache__/probe_spinglass_fourier_games.cpython-314.pyc` | 43038 | 2026-11-29 21:41:16 | `727594F56F7BC7F59C9C47C62BB61ED02F569611D54299F53D18A4F604144A5C` | U | A3 CPython 3.14 bytecode of probe_spinglass_fourier_games.py |
| 5 | `lab/figures/neon4_leeyang_games_horizon.png` | 309401 | 2026-11-29 21:58:45 | `E80424A2DED73633EECF184430A0CCF08B7982FCF97C2BCF93B16F8A921FAA5D` | T | A3 matplotlib output of plot_neon4_visuals.py |
| 6 | `lab/figures/neon4_opposite_and_spinglass.png` | 430055 | 2026-11-29 21:58:44 | `B397738795252117C1EA32E8A84A3E59CAC570CEB82D70897C88109E1815D472` | T | A3 matplotlib output of plot_neon4_visuals.py |
| 7 | `lab/figures/neon4_wave2_beta19_entropy_sat.png` | 415512 | 2026-11-29 23:56:32 | `4AEBE5FC6665B20E7BEDED262D551499A47FC15BFAFC741C1A2EDAD02E79B5F7` | T | A3 matplotlib output of plot_wave2_visuals.py |
| 8 | `lab/plot_neon4_visuals.py` | 13447 | 2026-11-29 21:58:09 | `0277DADC72C1E145D0EF35CB6507ACD462196F37AB1F6B192C55889E1F2566F9` | T | A2 no model name; filename/README attribute to Neon |
| 9 | `lab/plot_wave2_visuals.py` | 7930 | 2026-11-29 23:56:29 | `9CD36C7A453D04CE5FB8DA9DD9265A7A26851D75559A05BACEC96AE8B075A0E6` | T | A1 docstring names Neon 4 |
| 10 | `lab/probe_behrend_horizon.py` | 16433 | 2026-11-29 21:39:05 | `4CB7324EB521F42E86EC168AAC8ACA2B8AAFB439E188F61743B756D69A157615` | T | A1 docstring "Neon 4 (Gemini 4) independent computational probe" |
| 11 | `lab/probe_opposite_duals.py` | 33823 | 2026-11-29 21:49:06 | `D8A6566AB5CD3623BE6DE466234311414B2D19C9BB90E05CCFAB3FEBC71E94CF` | T | A1 same docstring |
| 12 | `lab/probe_spinglass_fourier_games.py` | 29806 | 2026-11-29 21:41:33 | `29D4366307422C688DAE231FDA3BEB3058E7CF426051093B73B60242D880A3A7` | T | A1 same docstring |
| 13 | `lab/probe_wave2_flows.py` | 20667 | 2026-11-29 23:54:17 | `62084A1FE814BA8C2EC2D4A7970A113CCF234494E5BC41E9F3E3C04853276C06` | T | A1 docstring "Seat: Neon 4 (Gemini)" |
| 14 | `lab/results/beta_exact_rust.jsonl` | 11872 | 2026-11-29 23:38:18 | `896A1DAED012CF97D990F9C618742E39349F6BCA9602FDC893A8F8F1E0172A05` | T | A3 output of rust/beta_exact |
| 15 | `lab/results/entropy_I3_1_46.jsonl` | 5759 | 2026-11-29 23:36:39 | `5EB77FDFAC69730DD418B7AEBF3AD3E9434DD57D2589AF73254ECC2B2941F872` | T | A3 partial run of rust/entropy_sat (identical prefix of the 1..52 file) |
| 16 | `lab/results/entropy_I3_1_52.jsonl` | 6547 | 2026-11-29 23:37:27 | `D40A7D725BDBEBB6F0F4A56EFC8E028EFF74FB70A8EB68DDF5C143DADE43B333` | T | A3 output of rust/entropy_sat |
| 17 | `lab/results/probe_behrend_horizon.json` | 11218 | 2026-11-29 21:39:27 | `BFA98F16B3B26C84FCFD94E651C27FFB39608716DD39E4F3AD6F5EADBCA5C8BB` | T | A3 output of probe_behrend_horizon.py |
| 18 | `lab/results/probe_opposite_duals.json` | 55097 | 2026-11-29 21:50:00 | `8A3E4120467A24C05B3B1AE18E491E69687CB789843FCE3AD76990DA6E3A449F` | T | A3 output of probe_opposite_duals.py |
| 19 | `lab/results/probe_spinglass_fourier_games.json` | 67162 | 2026-11-29 21:41:43 | `1E7283EB63111060DE60B36B5DA48C6111CAC57E75485E5D6C41B3FA02C6C177` | T | A3 output of probe_spinglass_fourier_games.py |
| 20 | `lab/results/probe_wave2_flows.json` | 37962 | 2026-11-29 23:54:30 | `2E85484D65718AB3B9DBCBEE1EE7F6ACE76FE2240FB4F4205888B4B25663AB09` | T | A3 output of probe_wave2_flows.py (meta seat "Neon 4 (Gemini)") |
| 21 | `lab/results/saturation_s3_1_44.jsonl` | 3646 | 2026-11-29 23:36:39 | `60060FADA3C461609FC0C96227BB06CB725811A9A640B66CE583820393AF7330` | T | A3 partial run of rust/entropy_sat sat (consistent) |
| 22 | `lab/results/saturation_s3_1_58.jsonl` | 4960 | 2026-11-29 23:37:32 | `04AF5C2E50ACC1032DEC88F9CD0540A247AA9592605A989C1EDDB006AD34DBF9` | T | A3 partial run (consistent) |
| 23 | `lab/results/saturation_s3_1_64.jsonl` | 5530 | 2026-11-29 23:43:18 | `C8C3E7708A71F365B74BCD33788EC8172F5734E35DA341EE804FCED1FD154273` | T | A3 partial run (consistent) |
| 24 | `lab/results/saturation_s3_1_65.jsonl` | 5628 | 2026-11-29 23:44:13 | `51F7C616DB26802D13082C6594FE060D0B30AB3E72E659EDEEF88642751ACF02` | T | A3 final s_3 run |
| 25 | `lab/results/verify_beta_independent.log` | 2248 | 2026-11-29 23:45:43 | `F8BA6DE521A45280134E62385D7A253397D9D2D28411CE5205CC4D180DD035AA` | T | A3 log of rust/verify_beta_independent |
| 26 | `lab/verify_all_probes.py` | 7889 | 2026-11-29 21:46:45 | `EF3F086D56EDE535AE9E725077EBE8D0AA1D7C0C43B9A75AC7164B8DD6430B2A` | T | A2 no model name; README attributes to Neon |
| 27 | `lean/.lake/build/ir/Neon4Erdos142.c` | 2991 | 2026-11-30 00:10:36 | `39EDBCDA798BA868258DDD1E73AF4D937CA30EC58E8D90CF46693101FB9691B7` | T | A3 Lean build (v4.35.0, commit eb6cafb7) |
| 28 | `lean/.lake/build/ir/Neon4Erdos142.c.hash` | 16 | 2026-11-30 00:10:36 | `B1B7F900902D53C1ABDAD5243D9CC4A4262F4FA21877CD1C9C40EF0628F30107` | T | A3 |
| 29 | `lean/.lake/build/ir/Neon4Erdos142.setup.json` | 1556 | 2026-11-30 00:10:36 | `238204EAAEB4F0F9D593DCE4BBC1739549C7CA58E924988FC70B9673497DCB9B` | T | A3 (contains absolute project paths) |
| 30 | `lean/.lake/build/ir/Neon4Erdos142/Base4Saturation.c` | 19436 | 2026-11-29 23:49:36 | `0C05B45BC9DB4F35E221C90B3627764DA50224D94732CE30AD2FE3BB039B1BEE` | U | A3 |
| 31 | `lean/.lake/build/ir/Neon4Erdos142/Base4Saturation.c.hash` | 16 | 2026-11-29 23:49:36 | `7F1808C11A3895E84AB22FFCF2DAC16DC06161B74032A0139FC61FDFC410100A` | U | A3 |
| 32 | `lean/.lake/build/ir/Neon4Erdos142/Base4Saturation.setup.json` | 582 | 2026-11-29 23:49:35 | `3CD8D6BA207EC8CA8B263BDF56B0E5E92AE929B4924332E999EACAA696E71CAF` | U | A3 |
| 33 | `lean/.lake/build/ir/Neon4Erdos142/Core.c` | 11154 | 2026-11-29 22:02:42 | `48E4AA7E6584F141BD3F858536F023E91859A3E606AC78E52D4A50BA5B8633FD` | T | A3 |
| 34 | `lean/.lake/build/ir/Neon4Erdos142/Core.c.hash` | 16 | 2026-11-29 22:02:42 | `D4B8E70ACE10FC74DC0A7ED55D4DAE97C0C80731AB730C423F15B80CFAE8C115` | T | A3 |
| 35 | `lean/.lake/build/ir/Neon4Erdos142/Core.setup.json` | 198 | 2026-11-29 22:02:39 | `B5346B274112C2A281FCE68F5809EECF9511D6278043CEBB5E361BEBA4081163` | T | A3 |
| 36 | `lean/.lake/build/ir/Neon4Erdos142/ExactWitnesses.c` | 28825 | 2026-11-29 22:03:34 | `94F4D3E5FE3A01C5979D9BF07B5F9543C61288CD216EB7D62619523E31ED4806` | T | A3 |
| 37 | `lean/.lake/build/ir/Neon4Erdos142/ExactWitnesses.c.hash` | 16 | 2026-11-29 22:03:34 | `F4C0561C000A764A36162E784B3825EA8242167ED270AD7498E369957B481A4A` | T | A3 |
| 38 | `lean/.lake/build/ir/Neon4Erdos142/ExactWitnesses.setup.json` | 581 | 2026-11-29 22:02:44 | `84FC48EE143E65CF6A9F8C3CF990270A77FB76BF99BD301369CBC749EA2BA9BF` | T | A3 |
| 39 | `lean/.lake/build/ir/Neon4Erdos142/FormalAudit.c` | 1431 | 2026-11-29 22:02:43 | `E421FB815334E53029F744831A8CD2AFA7A1C3FDBE3A9F3ABE079705CA6A3828` | T | A3 |
| 40 | `lean/.lake/build/ir/Neon4Erdos142/FormalAudit.c.hash` | 16 | 2026-11-29 22:02:43 | `76F58443C46AD8802DE61ACDAC7E7F173DC499B5D689F20820EF43F96692476A` | T | A3 |
| 41 | `lean/.lake/build/ir/Neon4Erdos142/FormalAudit.setup.json` | 384 | 2026-11-29 22:02:42 | `BFAB89C11BD7EA064F7BA2FAF6F3ADCFAE8EA97BE00C425B0364C0D6D7B85E22` | T | A3 |
| 42 | `lean/.lake/build/ir/Neon4Erdos142/Reductions.c` | 6147 | 2026-11-29 22:02:43 | `1CBFC3251BEA9BB8F5EEB279BA170ADCB01931974F1FA4F2D2F39263A4F843B8` | T | A3 |
| 43 | `lean/.lake/build/ir/Neon4Erdos142/Reductions.c.hash` | 16 | 2026-11-29 22:02:43 | `D9F6A9D6771FE855C8ADE8BF1C1DDF6642BBC08658994DEEAB2C4317B6F86110` | T | A3 |
| 44 | `lean/.lake/build/ir/Neon4Erdos142/Reductions.setup.json` | 383 | 2026-11-29 22:02:42 | `2BEFE2D9D3A1E7632F63DB6BF7761B430F642939D27F7DB84252CA105FB83EF5` | T | A3 |
| 45 | `lean/.lake/build/ir/Neon4Erdos142/Saturation.c` | 9880 | 2026-11-29 22:02:43 | `E7F7FF15C03623294E1280861694829137E98DFCD7887321525218465A69C1AA` | T | A3 |
| 46 | `lean/.lake/build/ir/Neon4Erdos142/Saturation.c.hash` | 16 | 2026-11-29 22:02:44 | `D8C849EB4710AF3CD1B8C1E900AE142CEB4A7E879ABB46979DE528592CC99210` | T | A3 |
| 47 | `lean/.lake/build/ir/Neon4Erdos142/Saturation.setup.json` | 383 | 2026-11-29 22:02:42 | `008C42F75D75F57EB5D630525AFFCBBAB8B47D5CCBE2064B14B05C1851455F4C` | T | A3 |
| 48 | `lean/.lake/build/ir/Neon4Erdos142/SoSBarrier.c` | 8248 | 2026-11-29 23:54:19 | `E2326D180545D38B05489FF35189F5FF95F2053CAC8AA1BBF9FB0C4197874741` | U | A3 |
| 49 | `lean/.lake/build/ir/Neon4Erdos142/SoSBarrier.c.hash` | 16 | 2026-11-29 23:54:19 | `C5D80B2876A75BBD579CD1FF679074E534D371C56B04015A13466EE23B17D878` | U | A3 |
| 50 | `lean/.lake/build/ir/Neon4Erdos142/SoSBarrier.setup.json` | 204 | 2026-11-29 23:54:18 | `348B714C735F9D1371CFA0C4BD09EAA4B095F25F22BAD2E81C0723337E70E4D5` | U | A3 |
| 51 | `lean/.lake/build/lib/lean/Neon4Erdos142.ilean` | 416 | 2026-11-30 00:10:36 | `34E84509F5BA63FF0B036BCA705464821E87D420861EB2A67048054E75FF913D` | T | A3 |
| 52 | `lean/.lake/build/lib/lean/Neon4Erdos142.ilean.hash` | 16 | 2026-11-30 00:10:36 | `4B7AC731472834EFD2B088BFAF3D945D3635B8F7D055320B8ED30A1EED7BB8C7` | T | A3 |
| 53 | `lean/.lake/build/lib/lean/Neon4Erdos142.olean` | 1984 | 2026-11-30 00:10:36 | `178A52A76D8752BE3074C00AAACD73ACC1EF6E0333019323475291DBA95E9AC5` | T | A3 |
| 54 | `lean/.lake/build/lib/lean/Neon4Erdos142.olean.hash` | 16 | 2026-11-30 00:10:36 | `2ED7F485DFE1393C23F209C66AE1EF13DE957E96A569FD3ED66629E6DFA402DA` | T | A3 |
| 55 | `lean/.lake/build/lib/lean/Neon4Erdos142.trace` | 3226 | 2026-11-30 00:10:36 | `91335D9321A5A0DCA8C0B512F8C28FE402E6F32C8396C01B21F4AE631D8C2754` | T | A3 (embeds local user-profile toolchain path) |
| 56 | `lean/.lake/build/lib/lean/Neon4Erdos142/Base4Saturation.ilean` | 23755 | 2026-11-29 23:49:36 | `3FF34AF778F9B9E0724295EFBC6514A5CCD3EC1B619BB2FE8F3AB76D36FB6ADB` | U | A3 |
| 57 | `lean/.lake/build/lib/lean/Neon4Erdos142/Base4Saturation.ilean.hash` | 16 | 2026-11-29 23:49:36 | `A712B3602337F9E349634F78C6ECF206F0D447047718BDEB04D0321708102792` | U | A3 |
| 58 | `lean/.lake/build/lib/lean/Neon4Erdos142/Base4Saturation.olean` | 1381080 | 2026-11-29 23:49:36 | `7F996E686C449236ACA9D1474EA18A4A27607B63157639B7D79F627D578D3330` | U | A3 |
| 59 | `lean/.lake/build/lib/lean/Neon4Erdos142/Base4Saturation.olean.hash` | 16 | 2026-11-29 23:49:36 | `0A2365B3D0300B1684320179E95C6F65FD909D996F39FD06BBE710A2F2C712F0` | U | A3 |
| 60 | `lean/.lake/build/lib/lean/Neon4Erdos142/Base4Saturation.trace` | 2519 | 2026-11-29 23:49:36 | `8B49100A20455B7C3E41F7FED9081EECC7C25A3F8DE985664A6EA39B8A00E2A0` | U | A3 (embeds local user-profile path) |
| 61 | `lean/.lake/build/lib/lean/Neon4Erdos142/Core.ilean` | 34192 | 2026-11-29 22:02:42 | `52DBA646B5D1BB9F3C9B80722C976474235523B337EF1989B335326B327F805A` | T | A3 |
| 62 | `lean/.lake/build/lib/lean/Neon4Erdos142/Core.ilean.hash` | 16 | 2026-11-29 22:02:42 | `7461A2E9AF75279E91109A57C989384499BD228E9B45E99FE8D7B4B73366167D` | T | A3 |
| 63 | `lean/.lake/build/lib/lean/Neon4Erdos142/Core.olean` | 1144704 | 2026-11-29 22:02:42 | `0BA1E6EB77952BC34DED15D7F7BE3ADE902130ED5B7AD15667EB4FAEF60885EF` | T | A3 |
| 64 | `lean/.lake/build/lib/lean/Neon4Erdos142/Core.olean.hash` | 16 | 2026-11-29 22:02:42 | `0C175F682E4FAE0A8298F198ED2384890B45A7B930E97474A64F639C7E0E99DD` | T | A3 |
| 65 | `lean/.lake/build/lib/lean/Neon4Erdos142/Core.trace` | 2158 | 2026-11-29 22:02:42 | `F441523CA692AD1BEECBE50376C21825882CC55C2ED1F6874AD57DEC3F2D6CBA` | T | A3 (embeds local user-profile path) |
| 66 | `lean/.lake/build/lib/lean/Neon4Erdos142/ExactWitnesses.ilean` | 13629 | 2026-11-29 22:03:34 | `8DC658CE7E6E7EB51E4B5BBBDA8D6C1057C5FD6DED5565603A3CBA261A9CCC39` | T | A3 |
| 67 | `lean/.lake/build/lib/lean/Neon4Erdos142/ExactWitnesses.ilean.hash` | 16 | 2026-11-29 22:03:34 | `ECE56C51B2A80E1917B5574A3D095700C7F34993C750AAA36ACACA5021FDC0B2` | T | A3 |
| 68 | `lean/.lake/build/lib/lean/Neon4Erdos142/ExactWitnesses.olean` | 430352 | 2026-11-29 22:03:34 | `4D7A6E9D3A68C10D31CBABAD1A97A1AF90FE42404A7B4CF96F51F16E7FB091B3` | T | A3 |
| 69 | `lean/.lake/build/lib/lean/Neon4Erdos142/ExactWitnesses.olean.hash` | 16 | 2026-11-29 22:03:34 | `1A0156A53B205F72191729C4F0EED3880F6E042F56BCBF205294C867CE7F1E0A` | T | A3 |
| 70 | `lean/.lake/build/lib/lean/Neon4Erdos142/ExactWitnesses.trace` | 2370 | 2026-11-29 22:03:34 | `66035A91F2C3A72C409EA8A3FB42136FFA7619D6BC7332C171D36C668CAF2708` | T | A3 (embeds local user-profile path) |
| 71 | `lean/.lake/build/lib/lean/Neon4Erdos142/FormalAudit.ilean` | 6037 | 2026-11-29 22:02:43 | `C4D37D23E3874000D6C8FECDE99BAEBA13172B0DC350C5681A19C59C4BA15FAD` | T | A3 |
| 72 | `lean/.lake/build/lib/lean/Neon4Erdos142/FormalAudit.ilean.hash` | 16 | 2026-11-29 22:02:43 | `4E7A75D9738C80BC51FFAC4CFA6DE71D97B8E20C678191072252F3745D98F818` | T | A3 |
| 73 | `lean/.lake/build/lib/lean/Neon4Erdos142/FormalAudit.olean` | 146768 | 2026-11-29 22:02:43 | `AE35A80CBE05808FE172F5009CD793F39113A3223E2FF228B0BF845C2C3B60EE` | T | A3 |
| 74 | `lean/.lake/build/lib/lean/Neon4Erdos142/FormalAudit.olean.hash` | 16 | 2026-11-29 22:02:43 | `1F2B9A275222D7C817AFF198FAA8EAC389D145A1FC8F93E03709D0D49109A0A3` | T | A3 |
| 75 | `lean/.lake/build/lib/lean/Neon4Erdos142/FormalAudit.trace` | 2330 | 2026-11-29 22:02:43 | `83EBC674E891E5C98767005BB7A3498F66EF45B03284BFA33C5028815BC7CE0B` | T | A3 (embeds local user-profile path) |
| 76 | `lean/.lake/build/lib/lean/Neon4Erdos142/Reductions.ilean` | 4501 | 2026-11-29 22:02:43 | `76125A742FFE50FCE66521B944783CF4CAF5901FD23293864AB888F4B9509222` | T | A3 |
| 77 | `lean/.lake/build/lib/lean/Neon4Erdos142/Reductions.ilean.hash` | 16 | 2026-11-29 22:02:43 | `C5EC4C64CD5B5BC9F1A350C3F90B78DA1D1597A5466AC7443D7EBF2F8AE4981B` | T | A3 |
| 78 | `lean/.lake/build/lib/lean/Neon4Erdos142/Reductions.olean` | 217232 | 2026-11-29 22:02:43 | `D4DA9063A18DD96C2FD8D2184258132363C32F53152D6DE6A8326AB37214BDE6` | T | A3 |
| 79 | `lean/.lake/build/lib/lean/Neon4Erdos142/Reductions.olean.hash` | 16 | 2026-11-29 22:02:43 | `0F58C1BD2DE76F05A9C855789895570E56C8DAED9772DCD53E86FAE0DAA7BD47` | T | A3 |
| 80 | `lean/.lake/build/lib/lean/Neon4Erdos142/Reductions.trace` | 2323 | 2026-11-29 22:02:43 | `E0FE0D273DDE051704DAFD03D58A648DDF3A0D414F27E1993EC7C5976E8C0566` | T | A3 (embeds local user-profile path) |
| 81 | `lean/.lake/build/lib/lean/Neon4Erdos142/Saturation.ilean` | 17031 | 2026-11-29 22:02:43 | `0F02E910426F4A63D0A0F326060D4691B9BC1DDF522CFF6381F6B10E85B99FD9` | T | A3 |
| 82 | `lean/.lake/build/lib/lean/Neon4Erdos142/Saturation.ilean.hash` | 16 | 2026-11-29 22:02:44 | `AC142D98CF2368A47200178B761A5D922E2EADBE8EE3BC481F713D4BDCC20081` | T | A3 |
| 83 | `lean/.lake/build/lib/lean/Neon4Erdos142/Saturation.olean` | 415984 | 2026-11-29 22:02:43 | `CA9491E5AA464CE013B17CB28AAFD2DB4B04BA93EC0A343C288AA0495D608D85` | T | A3 |
| 84 | `lean/.lake/build/lib/lean/Neon4Erdos142/Saturation.olean.hash` | 16 | 2026-11-29 22:02:44 | `5D0C571F3565AA3998B464B00E81EAADD3FCC2838CE69C94C4AF36D493122E90` | T | A3 |
| 85 | `lean/.lake/build/lib/lean/Neon4Erdos142/Saturation.trace` | 2323 | 2026-11-29 22:02:44 | `CCE93CBD83D722570E85361A3074A5F5D08D00DAA8E1F3FBF43062FC3022D867` | T | A3 (embeds local user-profile path) |
| 86 | `lean/.lake/build/lib/lean/Neon4Erdos142/SoSBarrier.ilean` | 8574 | 2026-11-29 23:54:19 | `5DB8CC4D1489D4A99D3B5C4208E04120EC4DF2CBAD91DCCCE1C58725E361B79E` | U | A3 |
| 87 | `lean/.lake/build/lib/lean/Neon4Erdos142/SoSBarrier.ilean.hash` | 16 | 2026-11-29 23:54:19 | `0D3FF8BBFBF960C5630CEDF9A21CC4E7478969C352175E5EF86B00798C222AEA` | U | A3 |
| 88 | `lean/.lake/build/lib/lean/Neon4Erdos142/SoSBarrier.olean` | 218112 | 2026-11-29 23:54:19 | `B5F80F50C7E62DF52BA71A423DFA86269B1C442EBE3F8E1CD120D4B891DA5A49` | U | A3 |
| 89 | `lean/.lake/build/lib/lean/Neon4Erdos142/SoSBarrier.olean.hash` | 16 | 2026-11-29 23:54:19 | `A69C67B71CB16AAB034BADD37B68D744C87AE14AB01ED710F0F1A4885EF37C60` | U | A3 |
| 90 | `lean/.lake/build/lib/lean/Neon4Erdos142/SoSBarrier.trace` | 2200 | 2026-11-29 23:54:19 | `E08BF4CFA7BDBE087B5CC57CAEA2FC2B2EF429E3976200533A2399C2A2771370` | U | A3 (embeds local user-profile path) |
| 91 | `lean/lake-manifest.json` | 150 | 2026-11-29 21:45:24 | `21254F001600A7D023ED213E46A89C09BE82204A37F7A41CAA3A812BC0E07B18` | T | A2 Lean project config (no packages: zero-Mathlib) |
| 92 | `lean/lakefile.toml` | 178 | 2026-11-29 21:42:42 | `8DA29AD5958B77D19F782A5C78B93B5B8D80CFF74276E71A9A78CA83B8A015BC` | T | A2 Lean project config (autoImplicit=false) |
| 93 | `lean/lean-toolchain` | 25 | 2026-11-29 21:42:41 | `CA5F1F601D34C49079E38D7E7041EB0F2A9C227FBC1DF0F404820069A052330C` | T | A2 pins leanprover/lean4:v4.35.0 |
| 94 | `lean/NegativeTamperTest.lean` | 428 | 2026-11-29 21:54:58 | `5D42022506A45031654A553BBBAC1F7506BDD1F7B883F7CF4DD45A93D1AD04D9` | T | A2 no header |
| 95 | `lean/Neon4Erdos142.lean` | 228 | 2026-11-29 23:57:13 | `3FDC8485CC3EC39C4019AD2F673BDBB72476EAE105B4E15800A55305A228E718` | T | A2 root import file |
| 96 | `lean/Neon4Erdos142/Base4Saturation.lean` | 15982 | 2026-11-29 23:49:33 | `3BAB6CA845FBBE41A5772E63BC7511EDC6A60480C80A00CBBE913374DB77E101` | T | A2 user copyright header; README lists as Neon |
| 97 | `lean/Neon4Erdos142/Core.lean` | 18476 | 2026-11-29 22:02:35 | `505A4557A73C710459DB7BFEE25751C8D1D6AD0E3AAA020F2984B6664824DD2F` | T | A2 user copyright header |
| 98 | `lean/Neon4Erdos142/ExactWitnesses.lean` | 7627 | 2026-11-29 22:01:54 | `89F141B2604EEC62E3E361D877F534F3A870C971EB072CC2CF42DA0011326221` | T | A2 user copyright header |
| 99 | `lean/Neon4Erdos142/FormalAudit.lean` | 5171 | 2026-11-29 22:01:49 | `9524816E00C4712D6D2D84CBA94EE30AACE1EAEB5F731F6A9C60546D7EB55B13` | T | A2 user copyright header |
| 100 | `lean/Neon4Erdos142/Reductions.lean` | 6617 | 2026-11-29 21:50:12 | `0B360D505A27CDDFE6AA6F32747042A258D9C1B10662A39B34A25AE8E9D51FB9` | T | A2 user copyright header |
| 101 | `lean/Neon4Erdos142/Saturation.lean` | 8454 | 2026-11-29 22:01:51 | `96ED5CB66DFBAD05FAB9293C22486372CE2598CBA22A1F51954E36405800C961` | T | A2 user copyright header |
| 102 | `lean/Neon4Erdos142/SoSBarrier.lean` | 4626 | 2026-11-29 23:54:15 | `4593CE1401C47E85F1E5C842DB50DD5FA4464FD7990398495431589165806436` | T | A2 user copyright header |
| 103 | `lean/VerifyAxioms.lean` | 1461 | 2026-11-29 23:57:13 | `9DD206917693301DBB393B37128FD93A79B2532A8445CDDE579F859FE9853AA7` | T | A2 no header |
| 104 | `NEON4_MASTER_DOSSIER.md` | 34419 | 2026-11-29 22:05:26 | `E0584A9F79B195250BC68BB25E40DBF2FC2E73E4B407FE8732D2F69B20E23B31` | T | A1 "Engine: Gemini 4 Neon" |
| 105 | `README.md` | 6364 | 2026-11-30 00:04:03 | `07E4021DE3D3F5801107ECDE15E3A35BEF3F58F954266F879CB3926E78827637` | T | A1 "produced interactively by Gemini 4 Neon" |
| 106 | `rust/beta_exact.exe` | 202752 | 2026-11-29 23:36:25 | `BA08E3544257ECE49797EADF9E824808A468E16907FA22C7E95C2FAAC7933609` | T | A3 rustc build (embeds local project path) |
| 107 | `rust/beta_exact.pdb` | 1470464 | 2026-11-29 23:36:25 | `4097141AD4FA0283AA8588335A5388A69C8224EA5AF5886F243FE7783E1E8C61` | T | A3 debug symbols (embeds local project path) |
| 108 | `rust/beta_exact.rs` | 19732 | 2026-11-29 23:35:59 | `54162ACB829B925DCD74FCA95655604336D054B53A9196AEDB830A949D46BCB6` | T | A1 author line names Gemini 4 Neon |
| 109 | `rust/entropy_sat.exe` | 263168 | 2026-11-29 23:42:41 | `03DEC754ABB20AF3CBE90F2AF4D21BA90D3E4A0C72DD54402B48ED1CF120D266` | T | A3 |
| 110 | `rust/entropy_sat.pdb` | 1536000 | 2026-11-29 23:42:41 | `12887BDBC98EBEC646FAA639FDF4B1AA3A98C7683409E4561FE40503BFF85522` | T | A3 |
| 111 | `rust/entropy_sat.rs` | 14097 | 2026-11-29 23:42:37 | `75F31FDE86BCEFD6A92691F523C35CAFF86225AADF3856A032DBA0B3D99C924E` | T | A2 no model name; README rust/ section |
| 112 | `rust/verify_beta_independent.exe` | 192512 | 2026-11-29 23:42:40 | `A491F130CAFFA55B373F577BFD0226BA4780C5D155B86E234A5E20FF84F710D0` | T | A3 |
| 113 | `rust/verify_beta_independent.pdb` | 1388544 | 2026-11-29 23:42:40 | `A033535E63B340D16C5C7C78C70270C3160B5B20AF331F0F7070015ACDC3D39D` | T | A3 |
| 114 | `rust/verify_beta_independent.rs` | 7983 | 2026-11-29 23:39:54 | `C68AB8672D06558AD23EC6896C53B74034D5239BF7C1FE7719DB781EB2E8F003` | T | A2 no model name; README rust/ section |
| 115 | `upstream-proposal/FormalConjectures142Patch.lean` | 4165 | 2026-11-30 00:02:25 | `1BE269FE35451C88512F33A011994BABFDAEF7BF98630E8B1248D3E2C97BA4AD` | T | A2 user-attributed; README lists it in the Neon dossier |
| 116 | `upstream-proposal/UPSTREAM_ISSUE_PROPOSAL.md` | 3722 | 2026-11-30 00:02:24 | `B1A8C55E4AB4719B5B7B0D765CD4EBA814C1E881A89178BBD4EEF6F6E2F10126` | T | A2 user-attributed; README lists it in the Neon dossier |

**What the non-text files are.**
- PNG: three 4-panel figures. Their annotations are fully determined by the plot scripts that were read.
- PYC: bytecode cache.
- EXE/PDB: Windows builds of the three Rust sources.
- `.olean`/`.ilean`: compiled Lean.
- `.c`: Lean-generated C IR.
- `.hash`: 16-hex-digit content hashes.
- `.setup.json`/`.trace`: Lake build records. They hold the toolchain path, Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and absolute paths.
- There are no PDF or HTML captures in this corpus.

### 1.3 Drift observed during the read

| File | Before (first hash pass, ~23:59) | After (00:27 snapshot) | Note |
|---|---|---|---|
| `CLAIMS.md` | 9925 B, 22:06:29, SHA-256 `4046D29AC684FFDDEBD04DDF1F94878D962C24E8C63AFB1DA67CC2A78A319A5F` | 14617 B, 00:04:01, `F87E9707…0341` | Wave-2 rewrite: adds C16–C21; axiom list grows from 17 to 23 |
| `README.md` | 5008 B, 22:06:31, `80E6FD497ED101838EFF04FE5D1EC3CFDA0C89CBC5DA30B6D5E4FFCD5D0D9D9F` | 6364 B, 00:04:03, `07E4021D…7637` | Adds rust/ and upstream-proposal/ and the 23-theorem count |
| `.gitignore`, `upstream-proposal/*` | absent | present (00:02–00:04) | New |
| 8 root `.lake` files | 23:57:13 | 00:10:36, **identical hashes** | Deterministic rebuild; re-committed in `0bdf2c9` (00:19) |

Both CLAIMS versions were read. Claims C01–C15 are textually the same in both, except that C15 now also mentions the Rust verifier.

---

## 2. Claim inventory

**Column legend.**
- *Label*: the corpus's own class or status, for example the epistemic class (A)–(F) or EXACT / numerical.
- *Location*: file:line ranges at snapshot time.
  - MASTER = `NEON4_MASTER_DOSSIER.md`
  - AUDIT = `AUDIT_LEDGER_R7.md`
  - CLAIMS = current `CLAIMS.md`
  - UPSTREAM = `upstream-proposal/UPSTREAM_ISSUE_PROPOSAL.md`
  - PATCH = `upstream-proposal/FormalConjectures142Patch.lean`
- *Flag*: looks-right / suspicious / likely-wrong / can't-tell.
- *References*: V# points to the primary-source checks in §5.2. "My check" points to the independent recomputation in §5.3.

### 2.1 Status and meta (README, headers)

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N001 | `STATUS\|Erdős #142\|open` | #142 ($10,000) remains open; "0 grand Mega-Atlas conjectures retired" | stated | implicit erdosproblems | README.md:3,6; CLAIMS:5; MASTER:6 | looks-right — erdosproblems DB: status "open", prize $10000 (V1) |
| N002 | `META\|provenance\|produced interactively by Gemini 4 Neon under the user's direction; not peer reviewed` | AI-use disclosure | B41 | — | README.md:65-69 | looks-right — consistent with headers and commit `e8e976c feat(neon4)` |
| N003 | `META\|epistemic labelling\|float64 outputs labelled numerical_approximation; all else exact` | B41 | — | — | README.md:67-68 | looks-right for the JSON keys (`_numerical`). Exception: SA₂ LP values (HiGHS float, no certificate) are labelled "Exact SA₂" in plot_wave2_visuals.py:141 |
| N004 | `META\|reproducibility\|uv/elan quickstart reproduces "ALL … CHECKS PASSED"` | A03/B43 | — | — | README.md:23-53 | can't-tell — not run (static rule). Quickstart omits the wave-2 scripts and the Rust build; scripts read `opus-dossier/data` and `lab/out` |
| N005 | `META\|Rust engines\|zero-unsafe Rust 1.94.1` | — | — | — | README.md:17 | looks-right for `#![forbid(unsafe_code)]`, present in all three .rs files; compiler version not checked |
| N006 | `META\|Lean library\|23 audited theorems, leanchecker verified` | — | — | — | README.md:16 | can't-tell — 23 `#print axioms` lines exist; there is no leanchecker log |
| N007 | `META\|figures\|three audited figures visualise the probes` | visual evidence | — | — | README.md:57-61 | looks-right — PNGs exist; content set by the plot scripts |

### 2.2 CLAIMS.md ledger C01–C21 and the axiom audit

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N010 | `FORMAL\|Neon4Erdos142/Saturation.lean\|saturation_quadratic_bound\|every maximal 3-AP-free A⊆[0,N): 2N ≤ 2s+3s(s−1)` | quadratic saturation lower bound (C01) | (B)/(E) EXACT | Lean + 2^N brute force | CLAIMS:23; Saturation.lean:169-187 | looks-right — standard double count (each pair has ≤3 completions); proof structure sound |
| N011 | `VALUE\|s_3(16)=4\|Neon (Lean exact_s3_16_eq_4 + brute force)` | tight at N=16 with witness [5,6,9,10] (0-based) | (B) EXACT | ExactWitnesses.lean | CLAIMS:23; ExactWitnesses.lean:111-141 | looks-right — witness checked by hand; my brute force (N≤17) gives s_3(16)=4 |
| N012 | `FORMAL\|Neon4Erdos142/FormalAudit.lean\|tautology_exploit_unconstrained_asymptotic\|∃ answer, ∀k, r k ~ answer k by answer:=r` | unconstrained existential is tautological (C02) | (D) EXACT [propext, Quot.sound] | mirrors 142.lean | CLAIMS:24; FormalAudit.lean:20-35 | looks-right but trivial — proves an existential over Neon's own Nat-valued AsympEquiv. It never imports the real 142.lean, which uses a `def … := sorry` placeholder (V2) |
| N013 | `FORMAL\|Neon4Erdos142/FormalAudit.lean\|oai_eq_fc_of_ge_two; oai_vs_fc_diverge_k0; _k1\|OAI and FC AP-freeness agree for k≥2, differ at k∈{0,1}` | definitional boundary audit (C03) | (D) EXACT; k≥2 lemma axiom-free | openai/math Model.lean; FC Basic.lean:198 | CLAIMS:25; FormalAudit.lean:40-83 | looks-right at mirror level — the OAI mirror matches Model.lean `HasAP` (V4); the FC mirror was not checked against Basic.lean |
| N014 | `STATUS\|formal-conjectures erdos_142.variants.lower\|tagged "research open" while 3.lean tags erdos_3 "research solved" via openai/math` | stale tag (C04) | (D) source audit | 142.lean, 3.lean, Model.lean | CLAIMS:26 | looks-right factually (V2, V3). The "stale" verdict presupposes accepting openai/math, which erdosproblems lists as "open (Lean)" (V1) |
| N015 | `CONSTRUCT\|carry-free product A+2mB\|k-AP-free in [0,2mv), size #A·#B, k≥3, m≥1` | supermultiplicativity (C05) | (E) EXACT [propext, Quot.sound] | Core.lean | CLAIMS:27; Core.lean:290-429 | looks-right — classical construction; the proof reads correctly |
| N016 | `FORMAL\|Neon4Erdos142/Core.lean\|validSubset_split_subadditive; validSubset_lipschitz_one; mono_N; mono_k\|subadditive, 1-Lipschitz, monotone` | structural laws (C05) | (E) | Core.lean | CLAIMS:27; Core.lean:39-202 | looks-right — elementary; `lipschitz_one` uses Classical.choice |
| N017 | `FORMAL\|Neon4Erdos142/Reductions.lean\|dyadic_telescoping_identity; pigeonhole_adjacent_ratio; monotone_grid_squeeze\|REDUCTION_ONLY lemmas` | reductions (C06) | (C) | Reductions.lean | CLAIMS:28; Reductions.lean:25-119 | looks-right — correct but mathematically trivial algebra and pigeonhole |
| N018 | `FORMAL\|Neon4Erdos142/ExactWitnesses.lean\|cantorCrystal14_blocks_all_27\|{0,1,3,4,9,10,12,13} maximal 3-AP-free in [0,27)` | ternary blocking (C06) | (C) EXACT [propext, Quot.sound] | certificate-checked decide | CLAIMS:28; ExactWitnesses.lean:143-168 | looks-right — digit-2 argument; `decide` runs on an explicit certificate |
| N019 | `VALUE\|s_3(1..36)=1,2,2,2,3,4(×11),5,6(×9),7(×6),8(×4)\|Neon P1A` | exact saturation numbers (C07) | (C) EXACT | probe + 2^N oracle N≤16 | CLAIMS:29; MASTER:68 | looks-right — my brute force (N≤17) is identical; consistent with the Rust run to N=65 |
| N020 | `VALUE\|s_4(1..22)=1,2,3,3,3,4,4,5,5,6,6,7,7,7,7,7,8,8,8,8,8,8\|Neon P1A` | exact 4-AP saturation (C07) | (C) EXACT | B&B only | CLAIMS:29; MASTER:70 | can't-tell — no independent oracle; only self-checks of maximality |
| N021 | `COMPUTE\|maximal 3-AP-free size spectrum N≤25\|no holes between s_3 and r_3` | interpolation check (C07) | (C) EXACT | P1A DFS; spectrum brute-forced N≤16 | CLAIMS:29; MASTER:71 | looks-right — every hole list in the JSON is empty |
| N022 | `COMPUTE\|cyclic Z/NZ Def A vs Def B, N≤34\|differ at 12 of 17 even N; Def B has 8 drops incl. 14→15: 6→4` | (C08) | (C)/(D) | P1B + Lean mod-2 lemma | CLAIMS:30 | looks-right — JSON splits at {2,6,8,14,16,18,20,22,24,26,32,34}; drops at N=7,15,17,19,21,23,25,33. The verifier checks witness validity only, not optimality |
| N023 | `COMPUTE\|affine-L-cut LP at N=40\|L=3,4,5→26.67; L=9→22.67; L=14→24.00 ("non-monotone in L")` | certified dual bounds (C09) | (C) EXACT Fraction duals | P1D | CLAIMS:31; MASTER:94-99 | suspicious — values and dual certificates are valid upper bounds. But each level uses only cut lengths {3,L} (`probe_opposite_duals.py:658`), so the levels are not nested and "non-monotone hierarchy" is an artifact |
| N024 | `COMPUTE\|Z_N(z) 3-AP independence polynomial N≤24\|100% log-concave and unimodal; not real-rooted` | (C10) | (C) EXACT coefficients | P2A + 2^N oracle N≤16 | CLAIMS:32; MASTER:107-108 | looks-right — exact integer checks; real-root counts 2/8, 5/9, 6/10 at N=14, 20, 24 (float) |
| N025 | `COMPUTE\|Lee–Yang zeros of Z_N\|closest zeros approach the positive real axis (min_dist 0.397→0.153)` | (C10) | numerical | P2A | CLAIMS:32; MASTER:108 | likely-wrong — every stored root has Re<0. "min_dist" is the distance to the origin, and the minimal argument stays 2.18–2.38 rad for N=10..24. The zeros approach z=0 from the left half-plane, not ℝ>0 |
| N026 | `COMPUTE\|E_3(N) extremizer landscape N≤38\|degeneracy 1–232; 15 2-swap basins (N=29); overlap gaps {9,10} (31), {5,6,7} (37); outer quartiles up to 1.80× (36)` | (C11) | (C) EXACT | P2B + oracle N≤16 | CLAIMS:33 | suspicious — counts match the JSON, but "up to 1.80×" is not the maximum (2.92 at N=9), and N=20 is centre-heavy (0.80). The OGP/glass vocabulary over-reads 4–106 exact optima |
| N027 | `COMPUTE\|P2C extremizers vs 200 random same-size sets\|E/#A³ lower 6.6–17.2%, K higher 22–25%, max Fourier bias lower 18–23%` | spectral inversion (C12) | exact E, K; numerical DFT | P2C | CLAIMS:34; MASTER:124-133 | suspicious — at N=20 Neon's own JSON gives K +19.8% and Fourier bias −16.7%, outside the stated ranges. Gowers U³ is *higher* for extremizers at N=14 and 38, which is not mentioned |
| N028 | `COMPUTE\|Sprague–Grundy G_3(1..21)\|1,0,0,1,1,0,0,0,0,3,3,0,0,0,0,0,2,0,0,0,0; 15 P-positions` | (C13) | (C) EXACT | P2D + unsymmetrized oracle N≤11 | CLAIMS:35; MASTER:141-143 | looks-right — my independent recomputation is identical |
| N029 | `COMPUTE\|SG pairing\|G(2m)=G(2m+1) for 8 consecutive pairs, breaking at (16,17)` | "8-pair illusion" (C13) | (C) | P2D | CLAIMS:35; MASTER:144; AUDIT:190 | likely-wrong (count) — it holds for 7 pairs (2..15), and holds again at (18,19) and (20,21) |
| N030 | `COMPUTE\|Maker–Breaker on 3-APs of [N]\|Maker-first wins from N=5; Maker-second wins from N=10` | ladder 5<9<10<17 (C13) | (C) EXACT | P2D | CLAIMS:35; MASTER:146-151 | looks-right — my recomputation is identical. The corpus "verifier" only re-reads the stored booleans |
| N031 | `VALUE\|W(3,2)=9\|classical van der Waerden` | ladder rung | — | — | MASTER:149 | looks-right |
| N032 | `COMPUTE\|density pigeonhole threshold\|2·r_3(N)<N first at N=17` | ladder rung | — | OEIS | MASTER:151 | looks-right (r_3(16)=r_3(17)=8) |
| N033 | `CONSTRUCT\|base-3 {0,1}-digit set ("Salem–Spencer base-3")\|limsup S(N)/N^{log₃2}=2^{log₃2}≈1.5485626526 at N=(3^{j+1}+1)/2; liminf 1 at 3^j` | exact limsup (C14) | (D)/(C) EXACT | P3A | CLAIMS:36; MASTER:163-167 | looks-right — elementary, and confirmed by my exhaustive check on [3^8,3^9] (peak at 9842). The name "Salem–Spencer" is a misnomer: this is the Erdős–Turán/Szekeres set |
| N034 | `META\|Opus E6\|E6 underestimated the limsup; true value 16.60% above Opus's 1.29152` | sibling error (C14, F05) | (D) | opus-dossier E6 | CLAIMS:36; MASTER:17,166-167; AUDIT:52-54 | likely-wrong — Opus E6 states two exact subsequential limits and notes that "the grid limsup (~1.54) is larger still" (opus-dossier lab note, present since `25c8b6b`). Also 2^α is 19.90% above 1.29152; 16.60% is relative to 2^α |
| N035 | `CONSTRUCT\|Behrend sphere d=11, m=14 in [0,27^11)\|max sphere count 9,194,279,765 at R=617 > 2^33=S(3^33) (×1.070355)` | exact Behrend count (C14) | (C) EXACT | P3B + dict-DP | CLAIMS:36; MASTER:171-173 | looks-right — my independent DP gives the same count and radius |
| N036 | `COMPUTE\|Behrend horizon\|first exact Behrend sphere beating the base-3 set is at N=3^33≈5.56×10^15` | (C14, F36) | (C) EXACT | P3B | CLAIMS:36; MASTER:168-174; AUDIT:184-185 | suspicious — (1) the grid is capped by d·(m−1)²≤14000 and is sparse for m>25, so minimality is not exhaustive; (2) the overtake is not stable (envelope ratio 0.769 at 10^16, above 1 only from 10^17); (3) it compares two constructions, not r_3 |
| N037 | `HYP\|Behrend/EHPS dimension-jump ripple\|excess a/(2d+1+2√(d(d+1)))~a/(4d)=O(1/√log N); 1.66% / 1.48% at d=10→11` | "damping theorem" (C14, F39) | analytic | P3C | CLAIMS:36; MASTER:175-178 | looks-right as calculus on the model deficit a·d+2L/d (my re-derivation agrees). "Cannot obstruct F₁" is about the construction only |
| N038 | `COMPUTE\|negative tamper suite\|Lean NegativeTamperTest exits 1; Python and Rust --expect-fail reject false claims` | (C15) | (F) | live runs; log | CLAIMS:37 | can't-tell — not run. The design is sound but thin: one false `decide`, and the Maker–Breaker check is not a recomputation. The Rust negative log is present |
| N039 | `DENSITY\|beta_3(D=19)=8/27` | V=14,273,328, E=19,925,242, period 27, first step 27, prefix_excess 104 (C16) | (A)/(C) EXACT dual-certified | beta_exact.rs + verify_beta_independent.rs | CLAIMS:38; beta_exact_rust.jsonl:19; log:11-12 | looks-right — witness word verified by me (density 8/27, first 3-AP step 27). The upper bound rests on the integer potential certificate, which was not re-run |
| N040 | `DENSITY\|beta_3(D=20..26)=8/27` | monotone sandwich (C16) | (A)/(C) | first_prog_step=27 | CLAIMS:38; probe_wave2_flows.py:117-130 | looks-right — β is nonincreasing in D and the witness is valid to step 26. Note the Cantor set mod 27 also gives 8/27 for every D≤26 (my check), so only the upper bound is new |
| N041 | `CONSTRUCT\|beta_3(19) optimal word 000001011010001000010000011\|not affine-equivalent (a·C_3+b mod 27) to the Cantor set` | "non-Cantor optimum" (C16) | (A) | Rust | CLAIMS:38 | looks-right — my check found 0 of 486 affine maps. The framing omits that C_3 itself is also optimal |
| N042 | `DENSITY\|beta_3(D=14..18)=6/19` | prefix excess 68; 3/3 match lab/out D=14..16 (C17) | (C) EXACT | Rust + sibling cross-check | CLAIMS:39; jsonl:14-18; log:1-10 | looks-right — certificates logged; the period-19 word has first step 19 (I checked the D=13 word) |
| N043 | `DENSITY\|beta_4(D=7..10)=6/11` | V=2,021,678 at D=8; first step 11 (C17) | (C) | Rust; D=9,10 by sandwich | CLAIMS:39; jsonl:26-27 | looks-right — D=7,8 certified; D=9,10 via the step-11 witness |
| N044 | `DENSITY\|beta_5(D=6)=11/17` | period 34, V=7,316,300 (C17) | (C) | Rust | CLAIMS:39; jsonl:33; log:17-18 | can't-tell — certificate logged, not re-run |
| N045 | `DENSITY\|beta_6(D=1..4)=5/6,4/5,4/5,4/5` | (C17) | (C) | Rust | CLAIMS:39; jsonl:34-37 | looks-right — simple periodic words; upper bounds certified in the log |
| N046 | `COMPUTE\|slow variation β_3(2D)/β_3(D)\|rises monotonically from 27/38 (D=8) to 76/81 (D=13)` | (C17) | (C) EXACT | wave-2 JSON | CLAIMS:39 | looks-right for D=8..13 only. D=1..7 oscillate: 1, 2/3, 8/9, 1, 9/11, 42/59, 27/38 |
| N047 | `COMPUTE\|deficit-model fits on β_3, D≤26\|cannot separate exponents in [0,1/2]` | (C17) | numerical | wave-2 fits | CLAIMS:39 | looks-right — R² is 0.926–0.935 for all five models; D=19..26 are constant (8/27) |
| N048 | `FORMAL\|Neon4Erdos142/Base4Saturation.lean\|opposite_erdos_142_theta_sqrt_all_N\|∀N≥1 ∃ maximal 3-AP-free A⊆[0,N) with #A²≤4N; so √(2N/3)≲s_3(N)≤2√N` | "Θ(√N) resolution" (C18) | (B) EXACT; uses Classical.choice | Lean + Rust | CLAIMS:40; Base4Saturation.lean:342-363 | looks-right — statement read; my check of the explicit construction for N=1..600 passes (max #A/√N = 1.996). Novelty not verified (§4) |
| N049 | `VALUE\|s_3(4^t)=2^t and s_3(4^t+1)=2^t+1, t=0..3\|Neon Rust B&B + Lean` | (C18) | (B)/(C) | saturation_s3_1_65.jsonl | CLAIMS:40 | looks-right — data; the witness at 64 is the base-4 {1,2}-digit set |
| N050 | `HYP\|s_3 monotone\|s_3(1..65) nondecreasing; falsifier = a drop beyond 65` | (C18) | (C) finite | Rust | CLAIMS:40 | looks-right as a finite statement; open beyond 65 |
| N051 | `COMPUTE\|SA₂ LP on H_3(N), N=3..25\|SA₂=2N/3 identically (LP₁=2N/3)` | (C19) | (B)/(C) | HiGHS + analytic witness | CLAIMS:41 | likely-wrong at N=4,5 — Neon's own JSON gives SA₂=3 and 4 (>2N/3). The LP₁ column is hard-coded as 2N/3 (`probe_wave2_flows.py:339`); in fact LP₁(4)=3 |
| N052 | `FORMAL\|Neon4Erdos142/SoSBarrier.lean\|sos2_sa2_blindness_barrier\|SoS₂(H_3(N))≥N/2 for all N` | (C19) | (B) EXACT [propext, Quot.sound] | Lean | CLAIMS:41; SoSBarrier.lean:75-102 | suspicious — Lean proves 7 scalar inequalities for (4,2,1), integer-vector PSD of one quadratic form, and Σ=2N. No SoS/SA relaxation is defined, so "SoS₂≥N/2" is informal glue. The uniform ½, ¼ moment point is mathematically fine |
| N053 | `COMPUTE\|I_3(N), N≤52\|I_3(52)=1,278,115,032; 0/52 log-concavity failures; peak log₂I_3/r_3=1.835180 at N=50 (7,726 extremizers)` | (C20) | (C) EXACT u128 | entropy_sat.rs; 32/32 vs lab/out | CLAIMS:42 | looks-right — my brute force (N≤17) is identical; partial runs consistent |
| N054 | `COMPUTE\|automaton states\|V(3,D)=I_3(2D) for D=1..19; predicts V(3,26)=I_3(52)` | "identity" (C20) | (C) EXACT | two Rust engines | CLAIMS:42 | looks-right but true by construction: a window of length 2D only contains 3-APs of step ≤D−1 |
| N055 | `META\|hostile audit of FORMALIZATION.md §6\|custom axiom answer_pos and non-inductive FormulaClass do not cure vacuity` | (C21) | (D)/(F) | lab/dedupe.py (outside corpus) | CLAIMS:43 | looks-right in substance (FORMALIZATION.md:121 proposes `axiom erdos_142.answer_pos`, "or a hypothesis"); "unsound" is overstated |
| N056 | `META\|Opus FO12 / GLM 1.2915\|"Salem–Spencer error" refuted` | (C21) | (D) | — | CLAIMS:43; probe_wave2_flows.py:448-464 | likely-wrong — FO12 says "two exact subsequential limits", which is true; there is nothing to refute |
| N057 | `META\|BOUND_ZOO B028; 34 schema violations\|caught by dedupe` | (C21) | (D) | outside corpus | CLAIMS:43 | can't-tell (outside corpus) |
| N058 | `META\|lab/dedupe.py\|23/23 tests pass, idempotent` | (C21) | (F) | outside corpus | CLAIMS:43 | can't-tell (outside corpus, not run) |
| N059 | `FORMAL\|lean/VerifyAxioms.lean\|23 headline theorems\|0 sorryAx, 0 ofReduceBool/trustCompiler, 0 custom axioms; 15/23 choice-free (1 axiom-free)` | axiom audit | (F) | printed output | CLAIMS:47-77; VerifyAxioms.lean:9-31 | looks-right for the sources — my grep finds no sorry, native_decide or axiom in the library files, and the counts match the printed list (not re-run) |
| N060 | `FORMAL\|module headers\|Core, Saturation, ExactWitnesses "zero-Classical.choice"` | headers | — | — | Core.lean:4; Saturation.lean:7; ExactWitnesses.lean:5 | likely-wrong — Neon's own `#print axioms` shows Classical.choice for validSubset_lipschitz_one, saturation_quadratic_bound, saturation_16_ge_4 and exact_s3_16_eq_4 |
| N061 | `FORMAL\|lake build\|exit 0 (10/10 jobs, 0 warnings); leanchecker exit 0; tamper test exit 1` | build status | (F) | live runs | CLAIMS:49 | can't-tell — not re-run. `.olean` files exist for all 8 modules, and the trace records Lean 4.35.0 commit eb6cafb7 |

### 2.3 NEON4_MASTER_DOSSIER.md (claims not already listed)

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N070 | `META\|workspace map\|four ecosystems: Codex/Astra 6.2, Claude Opus 5.5/Fable 5.2, MiniMax/OpenCode, Gemini 4 Neon` | dedup ledger | — | — | MASTER:10-19 | suspicious — omits the GLM seat (`seats/glm.md`, top-level GLM report), whose `lab/out` outputs wave-2 code itself consumes (variable `ent_glm`) |
| N071 | `META\|Codex coverage\|frontier survey; r_3/r_65→0; β_k(D) comparison; 13 minimal families on {1..8}; period-177 orbit at D=12; half game; ramp countermodel U(n)` | "not repeated" | — | sibling files | MASTER:16 | can't-tell (sibling). β_3(12)=56/177 with period 177 matches Neon's own Rust row |
| N072 | `META\|Opus E8\|float64 FFT Behrend scan "trapped" in the m=2 binary slice up to 10^6.5` | sibling artifact (F10) | (D) | opus-dossier E8 | MASTER:17,169; AUDIT:72-73 | can't-tell — Neon's own exact envelope also has best m=2 at 10^3–10^6, so this is the true small-N optimum rather than an artifact |
| N073 | `META\|MiniMax mcode-lab\|mirrors Codex scripts; echo-chamber risk; zero dependency taken` | — | — | — | MASTER:18 | can't-tell |
| N074 | `STATUS\|Erdős #3\|proved by OpenAI (paper dated Sept 23 2026; Lean in openai/math)` | "OpenAI Sept 23 2026 proof" | stated | openai/math; 3.lean | MASTER:19,205 | partially verified — 3.lean says "research solved" and "proved by an internal OpenAI model in September 2026" (V3); the erdosproblems DB says "open (Lean)", "not yet digested by a human reader" (V1) |
| N075 | `FORMAL\|formal-conjectures 142.lean\|def erdos_142.answer (k):ℕ→ℝ := sorry; theorem erdos_142 (k): r k ~[atTop] answer k` | quoted (lines 34-43) | quote | GitHub | MASTER:28-31 | looks-right (V2: declarations at ~32-42) |
| N076 | `FORMAL\|formal-conjectures 142.lean\|erdos_142, variants.isTheta, variants.three provable in one line once answer := r` | "tautology exploit" | proved (mirror) | — | MASTER:33 | looks-right — inherent to value-placeholder statements; the formal-conjectures README has no explicit rule on this (V2) |
| N077 | `FORMAL\|formal-conjectures 142.lean\|erdos_142, isTheta lack a 3≤k guard` | F02 | bug | — | MASTER:33; AUDIT:38-40 | looks-right (V2) |
| N078 | `BOUND\|k≥3\|upper\|OpenAI2026\|C_k N exp(−c_k (log log N)^{1+η_k})` | Lean `QuantitativeDensityBound` | "Lean-checked" | Model.lean:31-38 | MASTER:33; AUDIT:60,136 | partially verified — the definition text is confirmed (V4); its proof inside openai/math was not inspected; informal status still open (V1) |
| N079 | `BOUND\|k≥3\|upper\|OpenAI2026\|C_k N exp(−c_k (log N)^{ε_k}) (paper "quasipolynomial")` | unformalized preprint (F24) | preprint | paper.pdf | AUDIT:135-137 | can't-tell — PDF not read; the reference title in 3.lean ("Quasipolynomial Bounds for Arithmetic Progressions") is consistent |
| N080 | `META\|tier F₁ Hardy LE / o-minimal\|#142 open in F₁ and could be false; needs slow variation, no persistent oscillation` | OPEN | Hardy 1910; vdD–M–M 1994 | — | MASTER:38-40 | looks-right as framing (Hardy-field functions cannot oscillate) |
| N081 | `META\|tier F₂ log-periodic transseries\|open; base-3 set oscillates in [1,2^{log₃2}]` | OPEN | Écalle; Flajolet–Sedgewick | — | MASTER:41 | looks-right as framing |
| N082 | `META\|tier F₃ FP_rel(log N)\|(1±ε)-approx in poly(log N,1/ε) is a genuine non-tautological formalization` | OPEN (genuine) | — | — | MASTER:42 | looks-right as a proposal (HYP) |
| N083 | `META\|tier F₄ poly(N) FPTAS\|no known poly-in-N approximation of r_3` | OPEN | — | — | MASTER:43 | looks-right |
| N084 | `META\|tier F₅ computable\|trivially true` | TRIVIAL | — | — | MASTER:44 | looks-right |
| N085 | `META\|tier F₆ unconstrained\|1-line tautology` | proved | FormalAudit | — | MASTER:45 | looks-right |
| N086 | `META\|definability chain\|F₁⊂F₂⊂…⊂F₆` | hierarchy | — | — | MASTER:35 | suspicious — F₂ (real-parameter transseries) is not contained in F₃ (algorithms) without computable constants; it mixes function classes with algorithm classes |
| N087 | `META\|arithmetical hierarchy\|{q: q<c_k(α)} ∈ Π⁰₂` | blindspot F40 | — | — | MASTER:50 | likely-wrong — for a limsup of a computable sequence, the non-strict cut is Π⁰₂ and the strict cut is Σ⁰₃ |
| N088 | `META\|arithmetical hierarchy\|"limit exists and equals C₀" is Π⁰₃` | — | — | — | MASTER:51 | looks-right (for computable C₀) |
| N089 | `META\|limit constant\|a priori only a Δ⁰₃ real` | F40 | — | — | MASTER:52; AUDIT:198-199 | likely-wrong — a limit of a computable sequence, if it exists, is Δ⁰₂ (Shoenfield limit lemma) |
| N090 | `META\|ineffective proofs\|ergodic/ultrafilter proofs can never solve #142 in F₁ or F₃; quantitative regularity "logically mandatory"` | abductive consequence | Furstenberg 1977; Host–Kra | — | MASTER:53 | likely-wrong (overclaim) — ineffective arguments can still prove asymptotics, and proof mining can extract rates |
| N091 | `META\|complexity\|r_k(N) primitive recursive, O(N) space ("PSPACE")` | — | — | — | MASTER:48 | suspicious — O(N) space is exponential in the input length log N |
| N092 | `BOUND\|k=3\|lower (saturation s_3)\|Neon2026\|s_3(N)≥⌈(1+√(1+24N))/6⌉~√(2N/3)` | machine-checked | Saturation.lean | — | MASTER:62-64 | looks-right |
| N093 | `COMPUTE\|s_3 plateaus\|4 on [6..16] (11 lengths), 6 on [18..26], 7 on [27..32]` | EXACT | P1A | — | MASTER:69 | looks-right |
| N094 | `COMPUTE\|H_3(N) degrees\|deg(x)=⌊(N−x)/2⌋+⌊(x−1)/2⌋+min(x−1,N−x); centre≈N vs end≈N/2` | exact | — | — | MASTER:73 | looks-right (direct count) |
| N095 | `COMPUTE\|N=36 extremizers\|outer-quartile density 0.500 vs inner half 0.278 (1.80×)` | EXACT | P2B | — | MASTER:74 | looks-right for N=36 (2 extremizers); not a general law (0.80 at N=20) |
| N096 | `COMPUTE\|N=36 saturation witness\|{10,12,16,18,19,21,25,27}: 100% in the inner half` | EXACT (F38) | P1A | — | MASTER:75; AUDIT:192-193 | looks-right |
| N097 | `COMPUTE\|cyclic Def B drops\|4→3 (6→7), 6→4 (14→15), 8→6 (18→19, 20→21, 22→23), 8→7 (24→25), 9→8 (32→33)` | EXACT | P1B | — | MASTER:80 | looks-right but incomplete — omits 6→5 at 16→17. "Acquires odd prime factors 3, 5" does not fit the drops at prime N=7, 17, 19, 23 |
| N098 | `COMPUTE\|3-GP integer ratio at N=28\|max 23 (82.1%); asymptotically positive density` | EXACT + literature | Rankin 1961; Riddell 1969; McNew 2013 | — | MASTER:87 | looks-right |
| N099 | `COMPUTE\|3-GP rational ratio (ac=b²) at N=28\|max 21; density ≥0.719745` | EXACT + literature | — | — | MASTER:88 | looks-right (Rankin-type construction) |
| N100 | `COMPUTE\|Schur sum-free at N=28\|14=⌈N/2⌉` | EXACT | asserted in code | — | MASTER:89 | looks-right |
| N101 | `BOUND\|k=3\|both\|literature\|N exp(−(log N)^θ), θ∈[1/6,1/2]` | OPEN | Raghavan; Behrend/EHPS | — | MASTER:90 | looks-right (V5 for 1/6) |
| N102 | `COMPUTE\|x+2z=3y at N=28\|max 11; 7 vs 8 (3-AP) at N=14` | EXACT | P1C | — | MASTER:91 | looks-right (JSON) |
| N103 | `HYP\|x+2z=3y asymptotics\|true regime Behrend-type N exp(−c√log N)` | stated as regime | — | — | MASTER:91 | suspicious — only the lower bound is Behrend-type; no matching upper bound is known |
| N104 | `COMPUTE\|Sidon B₂ at N=28\|max 7` | EXACT | P1C | — | MASTER:92 | looks-right (the optimal 7-mark Golomb ruler has length 25) |
| N105 | `BOUND\|B₂ Sidon\|both\|literature\|F(N)=√N+O(N^{1/4}) "exact" via Singer + counting` | stated | Erdős #30 | — | MASTER:92 | likely-wrong — only the upper error O(N^{1/4}) is known; the lower bound is √N−O(N^{0.525}) via primes in short intervals, and that gap is the content of Erdős #30 |
| N106 | `COMPUTE\|LP reasoning\|4-AP/5-AP cuts add nothing since r_3(4)/4, r_3(5)/5 > 2/3` | EXACT | P1D | — | MASTER:96 | looks-right |
| N107 | `HYP\|LP cut selection\|target plateau-endpoint troughs (L=9,19,29,50…), never peaks (5,14,41)` | "deductive lesson" (F12) | P1D | — | MASTER:99; AUDIT:78-79 | suspicious — drawn from non-nested families at a few N; at N=15 the L=14 cut beats L=9 (8.857 < 9) |
| N108 | `COMPUTE\|specific heat\|C_V peak grows 2.15→10.12 at β=6.2` | numerical | P2A | — | MASTER:108 | suspicious — for most N the grid maximum sits at the scan edge β=−2, so "peak" is meaningful only at a few N |
| N109 | `COMPUTE\|log₂I_3/r_3 breathing\|1.3477 (14), 1.6522 (18), 1.5949 (20), 1.6563 (24)` | EXACT | P2A | — | MASTER:109 | looks-right |
| N110 | `BOUND\|k≥3\|both (counting)\|Morris2026\|log₂I_k(N)=Θ_k(r_k(N)) for all N` | literature (Morris–Ortega–Rué, July 2026) | — | — | MASTER:109 | looks-right (V8: arXiv:2607.17746) |
| N111 | `HYP\|Pollard–Codex (Nov 27 2026)\|log₂I_k/r_k→1 outside a log-density-0 set` | cited as a result | workspace SOURCES.md S26 | — | MASTER:109; AUDIT:171-172 | can't-tell — no public record found (V9); the workspace's own SOURCES.md labels it AI-generated |
| N112 | `COMPUTE\|ground-state degeneracy\|1 (unique palindrome) at 14; 2 chiral at 20,24,26,32,36; 220 (19), 232 (23), 106 (29), 86 (38)` | EXACT | P2B | — | MASTER:113 | looks-right (my DFS: N=14→1, 20→2, 30→1, 36→2, 40→20); the list omits N=30, also a unique palindrome |
| N113 | `COMPUTE\|2-swap components\|15 (N=29, 106 states); 10 (21); 9 (31); 10 (35)` | EXACT | P2B | — | MASTER:114 | looks-right (JSON) |
| N114 | `COMPUTE\|overlap gaps\|{5} (15), {7} (27), {9,10} (31), {5} (33), {5,6,7} (37)` | "exact OGP" | P2B | — | MASTER:115-120 | looks-right (JSON); statistically trivial with 4–12 states |
| N115 | `HYP\|ergodicity breaking\|local search / MCMC / annealing suffer spin-glass ergodicity breaking on H_3(N)` | implication (F35) | P2B | — | MASTER:121; AUDIT:177-178 | suspicious — disconnection of exact optima under optimum-to-optimum swaps says little about MCMC over all states |
| N116 | `COMPUTE\|P2C N=14\|E 0.4219 vs 0.4612; K 3.375 vs 2.708; bias 0.529 vs 0.684; U² 0.2353 vs 0.2486` | exact / numerical | P2C | — | MASTER:128 | looks-right (JSON) |
| N117 | `COMPUTE\|P2C N=26, 36, 38\|rows as tabulated` | exact / numerical | P2C | — | MASTER:129-131 | looks-right (JSON); the N=20 and N=32 rows are omitted from the table |
| N118 | `HYP\|Fourier mechanism\|random subsets peak at r=1 (≈2/π envelope); extremizers interfere destructively; Kelley–Meka regime only beyond an equidistribution horizon` | "exact mechanism" | — | — | MASTER:133 | can't-tell — heuristic; the 2/π envelope arithmetic is right |
| N119 | `COMPUTE\|SG winning openings\|endpoints for even N (4,10); centre for odd N (5,11,17)` | EXACT | P2D | — | MASTER:143 | looks-right (JSON) |
| N120 | `HYP\|centre-play mirror poisoning\|taking the centre poisons mirror pairs, hence many P-positions` | discovery (F41) | P2D | — | MASTER:143; AUDIT:201-202 | can't-tell — plausible heuristic |
| N121 | `COMPUTE\|natural greedy (base-3 set) equals r_3 on [1..8], [10..19], [38..50], [119..136]` | EXACT | P2D vs OEIS mirror | — | MASTER:155 | looks-right (JSON; uses `opus-dossier` b003002) |
| N122 | `VALUE\|r_3((3^{k+1}+1)/2)=2^{k+1}, k=1..4 (N=5,14,41,122)\|OEIS A003002` | EXACT | OEIS | — | MASTER:155 | looks-right |
| N123 | `META\|history\|this resonance "deceived Erdős and Turán (1936)" into conjecturing r_3(N)=O(N^{log₃2})` | F37 | — | — | MASTER:155; AUDIT:189 | suspicious — the classical conjecture r_3((3^k+1)/2)=2^k is credited to Szekeres (reported by Erdős–Turán) |
| N124 | `COMPUTE\|greedy orders at N=211\|natural 32, centre-out 32, random 31.78, min-degree 36, boundary-in 35 vs r_3=43` | EXACT | P2D | — | MASTER:156 | looks-right (JSON) |
| N125 | `CONSTRUCT\|base-3 set at N=2·3^j\|ratio exactly 2^{1−α}≈1.29152` | EXACT | P3A | — | MASTER:166 | looks-right |
| N126 | `COMPUTE\|base-3 ratio on [3^8,3^9]\|unique maximum at 9842=(3^9+1)/2` | EXACT | P3A | — | MASTER:167 | looks-right (my check) |
| N127 | `COMPUTE\|m≥3 spheres overtake m=2\|at N=10^7 (d=10, m=3, count 4560)` | EXACT | P3B | — | MASTER:170 | looks-right — 4560 re-derived by hand (C(14,7)=3432 for m=2 at 3^14); decade resolution only |
| N128 | `COMPUTE\|pigeonhole Behrend bound overtakes base-3 set\|first at (11,33), N=65^11≈8.75×10^19` | EXACT | P3B | — | MASTER:174 | looks-right (JSON) |
| N129 | `BOUND\|k=3\|lower\|Behrend1946\|N exp(−(2√(2 ln 2)+o(1))√ln N)` | used as a=ln 2 | — | — | MASTER:176 | looks-right |
| N130 | `BOUND\|k=3\|lower\|Elsholtz2024\|N exp(−(2√(ln(24/7))+o(1))√ln N) (EHPS)` | a=½ln(24/7); also written 2√(log₂(24/7)) | — | — | MASTER:52,176; AUDIT:153 | looks-right (the log₂ form is the base-2 normalisation) |
| N131 | `HYP\|F₁ obstruction\|Behrend/EHPS dimension transitions cannot obstruct an F₁ formula` | abductive conclusion (F39) | P3C | — | MASTER:178; AUDIT:195-196 | suspicious — concerns the construction's model deficit, not r_3 |
| N132 | `META\|tunnel Ruzsa–Szemerédi\|3-AP-free A gives a tripartite graph with N·#A edge-disjoint triangles; Behrend forces superpolynomial removal bounds` | real transfer | — | — | MASTER:186-187 | looks-right (standard) |
| N133 | `META\|tunnel matrix multiplication\|ω<2.371552; CW hashing uses Behrend-type sets; BCCGNSU 2017 barrier` | real transfer | — | — | MASTER:188-189 | stale — ω<2.371339 (Alman–Duan–Vassilevska Williams–Xu–Xu–Zhou 2024) superseded 2.371552; the rest is standard |
| N134 | `META\|tunnel corners/NOF\|Jaber–Liu–Lovett–Ostuni–Sawhney arXiv:2504.07006: quasipolynomial corners → NOF lower bounds; corners ⇒ 3-AP, not conversely` | real transfer | arXiv:2504.07006 | — | MASTER:190-191 | looks-right (from memory; ID not re-checked this session) |
| N135 | `META\|tunnel tropical/symbolic dynamics\|β_k(D)=tropical eigenvalue; Σ_{k,∞} non-sofic zero-entropy hereditary shift with log₂p_N=Θ_k(r_k(N))` | real transfer (F34) | — | — | MASTER:192-193 | looks-right as framing. The Θ relies on Morris–Ortega–Rué; zero-entropy sofic shifts have polynomial complexity |
| N136 | `META\|tunnel Sárközy\|Green–Sawhney 2024 quasipolynomial upper bound; lower bound N^{0.7334} (Ruzsa)` | real transfer | — | — | MASTER:194-195 | looks-right with nuance — 0.7334 is the Beigel–Gasarch/Lewko refinement of Ruzsa's 0.733 |
| N137 | `META\|tunnel fractal\|Shmerkin 2017 dimension-1 Salem set with no 3-AP; Keleti 1998; Łaba–Pramanik 2009` | real transfer | — | — | MASTER:196-197 | looks-right |
| N138 | `META\|tunnel interference alignment / zero-error capacity\|fixed-base cap-set exponents vs Behrend` | real transfer | — | — | MASTER:198-199 | can't-tell (vague) |
| N139 | `GAP\|proof complexity\|minimal SoS degree certifying r_3(N)≤εN is open` | F31 | — | — | MASTER:200-201 | looks-right (open) |
| N140 | `META\|tunnel reverse mathematics\|qualitative Szemerédi in weak fragments (Avigad–Towsner / Kreuzer / Patey); ergodic proofs give zero quantitative leverage` | real transfer | — | — | MASTER:202-203 | suspicious — attribution unverified; "zero leverage" overclaims (proof mining) |
| N141 | `META\|tunnel AI-era forensics\|#3 and #142 are the ground-zero stress test of AI mathematics (late 2026)` | real transfer | — | — | MASTER:204-205 | can't-tell (opinion) |
| N142 | `FORMAL\|Neon4Erdos142 suite\|17 headline theorems across 5 modules; zero sorry; zero native_decide` | Portal VII | — | — | MASTER:209-219 | stale — 23 theorems in 7 modules after wave 2 (MASTER was not updated); no sorry or native_decide confirmed |
| N143 | `FORMAL\|Neon4Erdos142/ExactWitnesses.lean\|carryFree_cantor_squared\|64-element 3-AP-free set in [0,392)` | EXACT | — | — | MASTER:216; ExactWitnesses.lean:170-175 | looks-right |
| N144 | `FORMAL\|lean/NegativeTamperTest.lean\|tampered_false_saturation_17\|kernel rejects "satWitness16 saturates [0,17)"` | (F) | — | — | MASTER:217; NegativeTamperTest.lean:1-12 | looks-right in design (16 is unblocked); the in-file explanation "2·10−5=15<16" is muddled |

### 2.4 AUDIT_LEDGER_R7.md (findings not already listed)

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N150 | `META\|F01 self-bug\|DFS maximal-set enumerator dropped sets at the last site; caught by the 2^N oracle; fixed` | bug (fixed) | verify_all_probes | — | AUDIT:33-36 | looks-right — fix present (`probe_opposite_duals.py:111`) |
| N151 | `FORMAL\|formal-conjectures Basic.lean\|maxCard 0 N=N, maxCard 1 N=N, maxCard 2 N=1` | F02 | bug | Basic.lean | AUDIT:38-40 | can't-tell — Basic.lean not checked; contradicted by the upstream proposal (r 1 N = 0) |
| N152 | `META\|F03\|cyclic even-N wraparound degeneracy (Def A vs Def B)` | bug (math) | Lean + P1B | — | AUDIT:42-43 | looks-right |
| N153 | `META\|F04 self-bug\|KeyError in the extremizer enumerator; fixed via caps.get` | bug (fixed) | — | — | AUDIT:45-46 | looks-right (code line 185) |
| N154 | `META\|F06\|the user's unsolved-mathematics status.md: wrong arXiv ID, stale 1/9 frontier, says Erdős #3 still open` | error | gh api; first flagged by Codex | — | AUDIT:56-57 | partly right — the IDs (V6) and the 1/6 supersession (V5) are confirmed. "#3 still open" is what erdosproblems itself says ("open (Lean)", V1) |
| N155 | `BOUND\|k=3\|upper\|Raghavan2026\|N exp(−c (log N)^{1/6}(log log N)^{−1}) (v3 abstract)` | F08 | arXiv:2603.27045 | — | AUDIT:62-63 | looks-right (V5: abstract confirmed; v1 27 Mar, v3 15 May 2026) |
| N156 | `BOUND\|k=3\|upper\|Raghavan2026\|N exp(−c (log N/log log N)^{1/6}) (Theorem 1.4)` | F08 "body stronger than abstract"; used in F14 | arXiv body | — | AUDIT:62-63,89 | can't-tell — paper body not checked |
| N157 | `META\|F09 self-error\|initial Behrend crossover used L/d instead of 2L/d (doubling log₁₀N_cross 16.56→33.11)` | error (fixed) | self-audit | — | AUDIT:65-66 | looks-right (current code uses 2L/d) |
| N158 | `META\|F11\|openai_Progressions_Main.lean imports 98 modules with 6–10-word machine identifiers` | issue | — | — | AUDIT:75-76 | can't-tell |
| N159 | `META\|F13\|Erdős (1980, p. 92) uses the threshold r_k(N)+1` | issue | Erdős 1980 | — | AUDIT:81-82 | can't-tell |
| N160 | `BOUND\|k≥3\|lower\|Rankin1961\|N exp(−C_k (log N)^{1/⌈log₂k⌉}) (Rankin–O'Bryant)` | F14 | — | — | AUDIT:89 | looks-right |
| N161 | `COMPUTE\|F15\|exact r_3 stops at N=211 (OEIS); heuristics to ~10^3` | problem | OEIS A003002 | — | AUDIT:91-92 | looks-right (V10: b-file n=0..211) |
| N162 | `META\|F16\|aiXiv:2611.03316 (Zenodo 10.5281/zenodo.24643030, 2026-11-29) collides with arXiv:2611.03316, a graphene paper` | problem | — | — | AUDIT:94-95 | looks-right for the arXiv side (V7); the Zenodo record was not checked |
| N163 | `META\|F17\|Kıral and Pollard–Codex rely on AI proof generation plus AI review, without human refereeing` | concern | — | — | AUDIT:101-102 | looks-right as a concern — but Neon itself cites Pollard–Codex as a result (MASTER:109) |
| N164 | `META\|F18\|multi-agent hallucination amplification` | concern | — | — | AUDIT:104-105 | looks-right as a concern; its own example (Opus E6) is a mis-citation (N034) |
| N165 | `META\|F19\|attribution hygiene: no unformed company name as copyright holder` | concern | Playbook v1.3 | — | AUDIT:107-108 | can't-tell (policy; carries personal details, not repeated here) |
| N166 | `META\|F20\|zero-Mathlib suite; 13/17 choice-free; build/leanchecker/tamper results` | concern | — | — | AUDIT:110-111 | stale counts (15/23 now) |
| N167 | `META\|F21\|which function class defines a legitimate answer (F₁/F₂/F₃)` | dilemma | — | — | AUDIT:117-122 | looks-right (framing) |
| N168 | `META\|F22\|zero-Mathlib core (<5 s builds) vs Mathlib bridge for upstream submission` | dilemma | — | — | AUDIT:124-126 | looks-right (framing) |
| N169 | `META\|F23\|close the [1/6,1/2] exponent gap vs prove slow variation δ_k(2N)/δ_k(N)→1` | dilemma | — | — | AUDIT:128-129 | looks-right (framing) |
| N170 | `META\|F24\|openai/math paper claims quasipolynomial, the Lean proves only (log log N)^{1+η}; ComparatorChallenges exposes only ReciprocalProgressionTheorem` | conflict | paper.pdf; Model.lean | — | AUDIT:135-137 | partially verified (Lean side, V4). "Conflict" is overstated: a weaker formalized corollary is a scope gap, not a contradiction |
| N171 | `META\|F25\|OAI extremalNumber 0 N = 1 N = 0 vs FC maxCard 0 N = 1 N = N` | conflict | mirrors | — | AUDIT:139-140 | looks-right at mirror level (consistent with OAI HasAP, V4) |
| N172 | `HYP\|F26\|typical-scale extremizers MUST equidistribute macroscopically, vs 2:1 boundary bias at N≤38` | conflict | Codex SCALE_COMPARISON | — | AUDIT:142-143 | suspicious — equidistribution needs regular variation of r_3 (open, F29), and the boundary bias is not uniform at small N |
| N173 | `HYP\|F27\|lower Fourier bias and energy of extremizers "conflict" with Kelley–Meka high-bias necessity` | conflict | P2C | — | AUDIT:145-146 | suspicious — a pseudo-conflict (density-increment bias is relative to the ambient group, not to random sets). The quoted ranges (21–23% bias, 14–17% energy) disagree with Neon's JSON (bias −16.7..−22.8%, energy −6.6..−17.2%) |
| N174 | `GAP\|Lean formalization\|no Lean 4 proof of the Behrend/EHPS lower bound or Kelley–Meka/Bloom–Sisask/Raghavan bridged to 142.lean` | F28 gap | — | — | AUDIT:152-153 | suspicious — Mathlib already formalizes Behrend's construction and qualitative Roth (Dillies–Mehta); only the bridge to 142.lean is missing |
| N175 | `GAP\|deficit exponent\|existence of lim log log(N/r_k)/log log N, slow variation, and r_k/r_{k+1}→0 for any adjacent pair are unproved` | F29 gap | — | — | AUDIT:155-156 | looks-right |
| N176 | `GAP\|saturation s_3\|Θ(√N) and monotonicity open` | F30 gap | — | — | AUDIT:158-159 | stale — Θ(√N) is claimed proved in Base4Saturation.lean (C18); monotonicity is still open |
| N177 | `GAP\|SoS degree\|no SA/SoS degree lower bound for certifying r_3(N)=o(N)` | F31 gap | — | — | AUDIT:161-162 | looks-right (beyond the trivial degree-2 bound) |
| N178 | `GAP\|benchmark hole\|142.lean exploitable by reward-hacking provers without a semantic judge` | F32 hole | — | — | AUDIT:168-169 | looks-right (concern) |
| N179 | `GAP\|log-density theorems\|exceptional sets of log density 0 can hold spikes (ramp countermodel)` | F33 hole | Codex | — | AUDIT:171-172 | looks-right (logic) |
| N180 | `HYP\|thermodynamics\|h_top(Σ_{k,D})≥β_k(D)>0 but h_top(Σ_{k,∞})=0; bulk pressure erases r_k` | F34 hole | — | — | AUDIT:174-175 | looks-right (I_k(N)=2^{o(N)}) |
| N181 | `HYP\|MCMC\|2-swap Glauber not ergodic on E_3(N); local search permanently trapped` | F35 hole | P2B | — | AUDIT:177-178 | suspicious (overreach; see N115) |
| N182 | `META\|scale illusion\|every empirical regression on N≤10^6 sees only pre-Behrend Cantor/boundary artifacts` | F36 blindspot | P3B | — | AUDIT:184-185 | suspicious — exact optima are not Cantor-like (r_3(211)=43 vs base-3 count 32); the "horizon" is between two constructions |
| N183 | `HYP\|oscillation source\|any failure of an F₁ formula must come from a non-Behrend mechanism` | F39 blindspot | P3C | — | AUDIT:195-196 | suspicious (heuristic; presumes r_3 tracks Behrend) |
| N184 | `META\|F41\|15 of the first 21 intervals are P-positions (odd N 3,7,9,13,15,19,21 included)` | blindspot | P2D | — | AUDIT:201-202 | looks-right (my recomputation) |

### 2.5 Lean details (not covered above)

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N190 | `FORMAL\|Neon4Erdos142/Core.lean\|HasAP / APFree\|∃a d, 0<d ∧ ∀i<k, a+i·d∈A; k=0 makes every set non-free, k=1 every nonempty set` | definition | — | — | Core.lean:10-24 | looks-right — the same convention as openai/math (V4) |
| N191 | `FORMAL\|Neon4Erdos142/ExactWitnesses.lean\|maximal_of_satCert\|certificate-checked decide bridges Bool checks to IsMaximal3APFree` | design | — | — | ExactWitnesses.lean:16-109 | looks-right — avoids native_decide |
| N192 | `FORMAL\|Neon4Erdos142/Base4Saturation.lean\|base4ZeroOne_no_3ap_eq; base4ZeroOne_cover\|base-4 {0,1}-digit set Q_t is 3-AP-free and every x<4^t has x+a=2b+s(t), a,b∈Q_t` | lemmas | — | — | Base4Saturation.lean:35-156 | looks-right (digit argument; my numeric check of the resulting construction) |
| N193 | `FORMAL\|Neon4Erdos142/Base4Saturation.lean\|opposite_erdos_142_pow4_exact\|maximal set of size 2^t in [0,4^t) (shifted Q_t = {1,2}-digit set)` | EXACT; uses Classical.choice | — | — | Base4Saturation.lean:331-340 | looks-right |
| N194 | `FORMAL\|Neon4Erdos142/Base4Saturation.lean\|base4SatAt_isMaximal; base4Bridge_isMaximal\|shifted Q_t for s(t)<N≤4^t; Q_t∪(Q_t+2s(t)+1) for 4^t<N≤s(t+1)+1` | EXACT | — | — | Base4Saturation.lean:197-301 | looks-right (my check covers N≤600; note the shift relies on Nat truncated subtraction) |
| N195 | `FORMAL\|Neon4Erdos142/Base4Saturation.lean\|header\|√(2/3) ≤ liminf s_3/√N ≤ limsup ≤ 2; along 4^t: √(2/3)·2^t ≤ s_3(4^t) ≤ 2^t` | header claim | — | — | Base4Saturation.lean:5-15 | looks-right (follows from the two theorems) |
| N196 | `FORMAL\|Neon4Erdos142/SoSBarrier.lean\|sos2_moment_matrix_psd\|vᵀ(4M)v=(2v₀+Σv)²+Σv²≥0 for integer vectors` | EXACT | — | — | SoSBarrier.lean:39-73 | looks-right (algebra; integers only) |
| N197 | `FORMAL\|Neon4Erdos142/FormalAudit.lean\|cyclic_defA_vs_defB_diverge_mod2\|{0,1}⊂ℤ/2 has a 3-AP under Def A, none under Def B` | EXACT | — | — | FormalAudit.lean:85-108 | looks-right (one modulus only) |
| N198 | `FORMAL\|Neon4Erdos142/Reductions.lean\|adversarial_pigeonhole_equality_fails\|"adversarial strictness test"` | AdversarialTests | — | — | Reductions.lean:129-137 | suspicious — proves one concrete false inequality; does not test whether the hypotheses are necessary (the comment is muddled) |
| N199 | `FORMAL\|Neon4Erdos142/Reductions.lean\|nonvacuity_pigeonhole\|instance a=2^i, p/q=3/4, m=2` | NonVacuity | — | — | Reductions.lean:123-127 | looks-right |

### 2.6 Upstream proposal and patch

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N200 | `META\|upstream proposal\|ready-to-apply package for formal-conjectures; archived and "pushed to" a differently named repo; no unsolicited PR opened` | status | — | — | UPSTREAM:6; README.md:19 | suspicious — the named repository differs from this workspace's actual git remote; no PR or issue was verified |
| N201 | `STATUS\|formal-conjectures erdos_142.variants.lower\|misnamed: states an upper bound o(N/log N)` | issue 1 | 142.lean | — | UPSTREAM:12-21 | looks-right (V2: r_k = o(N/log N) with 1<k) |
| N202 | `FORMAL\|formal-conjectures 142.lean\|for k=1, r 1 N = 0` | issue 2 | — | — | UPSTREAM:23-26 | likely-wrong — contradicts Neon's own FC mirror and F02/F25 (maxCard 1 N = N) |
| N203 | `META\|Opus142Vacuity.lean\|vacuity also machine-audited there` | issue 3 | — | — | UPSTREAM:29 | can't-tell (outside corpus) |
| N204 | `FORMAL\|formal-conjectures 142.lean\|~[atTop] allows 0~0 without an eventual-nonzero hypothesis` | issue 4 | Mathlib IsEquivalent | — | UPSTREAM:33-34 | suspicious / moot — r_k(N)≥1 for N≥1 and IsEquivalent is symmetric, so r~f already forces f to be eventually nonzero |
| N205 | `FORMAL\|upstream-proposal/FormalConjectures142Patch.lean\|erdos_142_nonvacuous_F1; erdos_142_isTheta_nonvacuous_F1\|∃ HardyLETerm e, eventually 0<e and r_k~e (k≥3)` | proposed, open (sorry) | — | — | PATCH:31-73 | looks-right as a non-vacuous F₁ formulation. It is in a block comment and not compiled; restricting to F₁ may make #142 false |
| N206 | `FORMAL\|upstream-proposal/FormalConjectures142Patch.lean\|erdos_142_defect_exponent_exists_three\|∃β∈[1/6,1/2], log log(N/r_3)/log log N→β` | proposed, open | — | — | PATCH:75-83 | looks-right as an open statement |

### 2.7 Code-level and computational claims

| # | Claim key | Claim as stated (short) | Label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| N210 | `COMPUTE\|P1D certificate method\|round HiGHS duals to Fractions and set z=max(0,1−Aᵀy): an exact feasible dual, hence a valid upper bound` | method | — | — | probe_opposite_duals.py:677-698 | looks-right (weak duality) |
| N211 | `COMPUTE\|P3B Kronecker substitution\|exact big-int polynomial powers, checksum Σ=m^d, naive cross-check (d=4, m=5)` | method | — | — | probe_behrend_horizon.py:139-223 | looks-right |
| N212 | `COMPUTE\|beta_exact.rs certificate\|integer potential with h(u)≥h(v)+q·b−p on every edge ⇒ all cycle means ≤p/q` | method | — | — | beta_exact.rs:132-227 | looks-right (a sound max-mean-cycle certificate) |
| N213 | `COMPUTE\|verify_beta_independent.rs\|opposite bit order, HashMap BFS graph, forward Bellman–Ford, unrolled word check, --expect-fail negatives` | method | — | — | verify_beta_independent.rs:1-229; log:27-29 | looks-right — a genuine re-implementation of the same certificate idea |
| N214 | `COMPUTE\|entropy_sat.rs\|u128 bit-reversal blocking enumerates all 3-AP-free subsets; MRV B&B for s_3` | method | — | — | entropy_sat.rs:12-318 | looks-right — logic checked; outputs match my brute force for N≤17 |
| N215 | `COMPUTE\|OEIS mirrors k=3..6 (opus-dossier/data)\|monotone, 1-Lipschitz, subadditive; longest k=3 plateau: 40 on [174,193]` | audit | sibling b-files (SHA-256 recorded) | — | probe_wave2_flows.json | looks-right — data from a sibling mirror; endpoint values r_4(142)=58, r_5(115)=67, r_6(147)=95 not checked |
| N216 | `COMPUTE\|exceptional cutoffs\|δ_3(2D+1)/β_3(D)∈[1,1.317] for D≤26, inside the sandwich 1+D/L` | EXACT | — | — | probe_wave2_flows.py:236-251; JSON | looks-right (data) |
| N217 | `COMPUTE\|OC1 staircase\|Rankin exponent 1/⌈log₂k⌉ for k=3..16 vs upper shapes (Raghavan k=3; Green–Tao 2017 k=4; LSS 2024 k≥5)` | table | — | — | probe_wave2_flows.py:346-372 | looks-right |
| N218 | `COMPUTE\|witness_211_audit\|"found_in_repo": false while checked_file is set` | output | reads erdos142-opus-computation | — | probe_wave2_flows.py:393-401 | likely-wrong (cosmetic bug: the flag is never set True) |
| N219 | `COMPUTE\|P2B enumerator\|caps-pruned DFS enumerates all maximum 3-AP-free sets, N≤38` | method | — | — | probe_spinglass_fourier_games.py:168-197 | looks-right (top-coefficient cross-check N≤16; my counts match at N=14, 20, 30, 36, 40) |
| N220 | `COMPUTE\|P3A docstring\|limsup "≈1.54856207 at N=(3^{j+1}−1)/2"` | docstring | — | — | probe_behrend_horizon.py:12-14 | likely-wrong (typo: the value is 1.5485626526, at (3^{j+1}+1)/2; the code is right) |
| N221 | `COMPUTE\|verify_all_probes Maker–Breaker check\|"negative test" for MB thresholds` | (F) | — | — | verify_all_probes.py:131-136 | suspicious — re-reads the probe's own JSON booleans rather than recomputing |
| N222 | `COMPUTE\|P2D greedy data source\|OEIS r_3 read from opus-dossier/data/b003002.txt` | dependency | — | — | probe_spinglass_fourier_games.py:43,644 | looks-right (but a cross-model dependency, §7) |

### 2.8 Bounded-difference densities β_k(D), one row per (k, D)

All rows come from `lab/results/beta_exact_rust.jsonl` (line = row), plus the wave-2 sandwich rows.

- **Label:** EXACT, dual-certified (an integer potential fixed point over a De Bruijn graph of V states).
- **Default flag:** looks-right — the certificate design is sound; not re-run.
- **Words I checked independently:** k=3 at D=3, 9, 10, 13 and 19.
- **Recorded identity:** for k=3, V = I_3(2D) in every row (true by construction).

| # | Claim key | Witness word (period); V; first AP step | Location | Flag |
|---|---|---|---|---|
| N301 | `DENSITY\|beta_3(D=1)=2/3` | 011 (3); V=4; step 3 | jsonl:1 | looks-right |
| N302 | `DENSITY\|beta_3(D=2)=2/3` | 011 (3); V=13; step 3 | jsonl:2 | looks-right |
| N303 | `DENSITY\|beta_3(D=3)=1/2` | 00011011 (8); V=40; step 4 | jsonl:3 | looks-right (word checked) |
| N304 | `DENSITY\|beta_3(D=4)=4/9` | 000011011 (9); V=106; step 9 | jsonl:4 | looks-right (Cantor mod 9 also optimal) |
| N305 | `DENSITY\|beta_3(D=5)=4/9` | (9); V=278; step 9 | jsonl:5 | looks-right |
| N306 | `DENSITY\|beta_3(D=6)=4/9` | 001010011 (9); V=705 | jsonl:6 | looks-right |
| N307 | `DENSITY\|beta_3(D=7)=4/9` | (9); V=1760 | jsonl:7 | looks-right |
| N308 | `DENSITY\|beta_3(D=8)=4/9` | 000101101 (9); V=4151 | jsonl:8 | looks-right |
| N309 | `DENSITY\|beta_3(D=9)=2/5` | 0000011011 (10); V=9526; step 10 | jsonl:9 | looks-right (word checked) |
| N310 | `DENSITY\|beta_3(D=10)=4/11` | 00000101101 (11); V=20944; step 11 | jsonl:10 | looks-right (word checked) |
| N311 | `DENSITY\|beta_3(D=11)=1/3` | (24); V=45589; step 12 | jsonl:11 | looks-right |
| N312 | `DENSITY\|beta_3(D=12)=56/177` | (177); V=96847; step 13; prefix excess 632 | jsonl:12 | looks-right (matches the Codex period-177 report) |
| N313 | `DENSITY\|beta_3(D=13)=6/19` | 0000010100000110011 (19); V=204380; step 19 | jsonl:13 | looks-right (word checked) |
| N314 | `DENSITY\|beta_3(D=14)=6/19` | (19); V=425859 | jsonl:14; log:1-2 | looks-right (independent verifier PASS) |
| N315 | `DENSITY\|beta_3(D=15)=6/19` | (19); V=880288 | jsonl:15; log:3-4 | looks-right |
| N316 | `DENSITY\|beta_3(D=16)=6/19` | (19); V=1794256 | jsonl:16; log:5-6 | looks-right |
| N317 | `DENSITY\|beta_3(D=17)=6/19` | (19); V=3623774 | jsonl:17; log:7-8 | looks-right |
| N318 | `DENSITY\|beta_3(D=18)=6/19` | (19); V=7207773 | jsonl:18; log:9-10 | looks-right |
| N319 | `DENSITY\|beta_3(D=19)=8/27` | (27); V=14273328; step 27 | jsonl:19; log:11-12 | looks-right (word checked; certificate not re-run) |
| N320 | `DENSITY\|beta_3(D=20)=8/27` | sandwich | wave-2 JSON | looks-right |
| N321 | `DENSITY\|beta_3(D=21)=8/27` | sandwich | wave-2 JSON | looks-right |
| N322 | `DENSITY\|beta_3(D=22)=8/27` | sandwich | wave-2 JSON | looks-right |
| N323 | `DENSITY\|beta_3(D=23)=8/27` | sandwich | wave-2 JSON | looks-right |
| N324 | `DENSITY\|beta_3(D=24)=8/27` | sandwich | wave-2 JSON | looks-right |
| N325 | `DENSITY\|beta_3(D=25)=8/27` | sandwich | wave-2 JSON | looks-right |
| N326 | `DENSITY\|beta_3(D=26)=8/27` | sandwich | wave-2 JSON | looks-right |
| N327 | `DENSITY\|beta_4(D=1)=3/4` | 0111 (4); V=8; step 2 | jsonl:20 | looks-right |
| N328 | `DENSITY\|beta_4(D=2)=2/3` | 001110110111 (12); V=56; step 4 | jsonl:21 | looks-right |
| N329 | `DENSITY\|beta_4(D=3)=2/3` | (12); V=364; step 4 | jsonl:22 | looks-right |
| N330 | `DENSITY\|beta_4(D=4)=3/5` | 01011 (5); V=2233; step 5 | jsonl:23 | looks-right |
| N331 | `DENSITY\|beta_4(D=5)=4/7` | 0010111 (7); V=12903; step 7 | jsonl:24 | looks-right |
| N332 | `DENSITY\|beta_4(D=6)=4/7` | 0011101 (7); V=71583; step 7 | jsonl:25 | looks-right |
| N333 | `DENSITY\|beta_4(D=7)=6/11` | 00010110111 (11); V=386543; step 11 | jsonl:26; log:13-14 | looks-right |
| N334 | `DENSITY\|beta_4(D=8)=6/11` | (11); V=2021678; step 11 | jsonl:27; log:15-16 | looks-right |
| N335 | `DENSITY\|beta_4(D=9)=6/11` | sandwich | wave-2 JSON | looks-right |
| N336 | `DENSITY\|beta_4(D=10)=6/11` | sandwich | wave-2 JSON | looks-right |
| N337 | `DENSITY\|beta_5(D=1)=4/5` | 01111 (5); V=16; step 5 | jsonl:28 | looks-right |
| N338 | `DENSITY\|beta_5(D=2)=4/5` | (5); V=236 | jsonl:29 | looks-right |
| N339 | `DENSITY\|beta_5(D=3)=4/5` | (5); V=3345 | jsonl:30 | looks-right |
| N340 | `DENSITY\|beta_5(D=4)=4/5` | (5); V=45132 | jsonl:31 | looks-right |
| N341 | `DENSITY\|beta_5(D=5)=2/3` | (24); V=590631; step 6 | jsonl:32 | can't-tell (not re-run) |
| N342 | `DENSITY\|beta_5(D=6)=11/17` | (34); V=7316300; step 7 | jsonl:33; log:17-18 | can't-tell (not re-run) |
| N343 | `DENSITY\|beta_6(D=1)=5/6` | 011111 (6); V=32; step 2 | jsonl:34; log:19-20 | looks-right |
| N344 | `DENSITY\|beta_6(D=2)=4/5` | 01111 (5); V=976; step 5 | jsonl:35; log:21-22 | looks-right |
| N345 | `DENSITY\|beta_6(D=3)=4/5` | (5); V=28821 | jsonl:36; log:23-24 | looks-right |
| N346 | `DENSITY\|beta_6(D=4)=4/5` | (5); V=823579 | jsonl:37; log:25-26 | looks-right |

### 2.9 Exact values and sequences

| # | Claim key | Claim as stated (short) | Label | Location | Flag — reason |
|---|---|---|---|---|---|
| N400 | `VALUE\|r_3(1..52)=1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,9,9,9,9,10,10,11,11,11,11,12,12,13,13,13,13,14,14,14,14,15,16(×10: N=41..50),17,17\|Neon entropy_sat.rs` | degree of Z_N | EXACT | entropy_I3_1_52.jsonl | looks-right — agrees with OEIS A003002 as far as I recall; my brute force (N≤17) and DFS (N=14, 20, 30, 36, 40) |
| N401 | `VALUE\|r_3(211)=43\|OEIS A003002 b-file (via opus-dossier mirror)` | — | data | probe_wave2_flows.json; MASTER:156 | looks-right (b-file range confirmed, V10; the value itself was not re-read) |
| N402 | `VALUE\|r_3(40)=15\|Neon` | — | EXACT | CLAIMS:31 | looks-right (my DFS) |
| N403 | `VALUE\|r_4(142)=58; r_5(115)=67; r_6(147)=95\|opus-dossier OEIS mirrors` | b-file endpoints | data | probe_wave2_flows.json | can't-tell |
| N404 | `COMPUTE\|number of maximum 3-AP-free subsets of [N], N=1..52\|1,1,3,2,1,4,10,25,4,24,7,25,6,1,4,14,43,97,220,2,18,62,232,2,33,2,12,36,106,1,11,2,4,14,40,2,4,86,307,20,1,4,14,41,99,266,674,1505,3510,7726,14,50` | top coefficient | EXACT | entropy_I3_1_52.jsonl | looks-right (spot checks) |
| N405 | `COMPUTE\|I_3(N), N=1..52\|2,4,7,13,23,40,65,106,169,278,443,705,1117,1760,2692,4151,6314,9526,14127,20944,30848,45589,66495,96847,140840,204380,293822,425859,613446,880288,1258349,1794256,2545965,3623774,5123746,7207773,10159163,14273328,19925242,27893419,38894644,54026402,74767979,103248900,142261028,196260395,269578040,369130957,505738267,690413019,938939796,1278115032` | — | EXACT | entropy_I3_1_52.jsonl | looks-right (brute force N≤17) |
| N406 | `COMPUTE\|cyclic r_3(ℤ/N) Def A / Def B, N=1..34\|e.g. N=14: 4/6; 18: 5/8; 34: 8/10 (interval 13)` | — | EXACT | probe_opposite_duals.json | looks-right (witness validity only) |
| N407 | `VALUE\|s_3(1..65)=1,2,2,2,3,4(×11),5,6(×9),7(×6),8(×32: N=33..64),9\|Neon Rust` | — | EXACT | saturation_s3_1_65.jsonl | looks-right (brute force N≤17; Lean bounds; four partial runs consistent) |

---

## 3. Computations

| Experiment | Code | Inputs / range | Outputs | Verification method (from their docs and code) | Reproducible? |
|---|---|---|---|---|---|
| P1A saturation spectrum, s_3, s_4 | lab/probe_opposite_duals.py | spectrum DFS N=1..25; s_3 B&B N=1..36; s_4 N=1..22 | probe_opposite_duals.json | 2^N brute force N≤16 (s_3, r_3, spectrum counts); witness maximality N≤36; asserts the quadratic bound | yes with uv+numpy+scipy (pure Python for P1A) |
| P1B cyclic Def A/B | same | N=1..34 | same JSON | probe re-checks N≤16 without symmetry breaking; verifier checks witness validity only | yes |
| P1C one-flip | same | six patterns, N=1..28 | same JSON | none beyond the Schur assertion ⌈N/2⌉ | yes |
| P1D affine-L LP | same | N∈{15,…,40}, L∈{3,4,5,9,14} (cuts {3,L} only) | same JSON | exact Fraction dual feasibility; `dual_obj ≥ r_3(N)` asserted | yes (HiGHS version-dependent duals, but the certificate is exact) |
| P2A partition function | lab/probe_spinglass_fourier_games.py | N=1..24 | probe_spinglass_fourier_games.json | coefficients vs 2^N brute force N≤16; roots and C_V float | yes |
| P2B extremizer landscape | same | N=1..38 | same JSON | degeneracy = top coefficient (N≤16) | yes |
| P2C additive anatomy | same | N∈{14,20,26,32,36,38}; 200 random sets (seed 20261129) | same JSON | none independent; DFT/Gowers float | yes (seeded) |
| P2D games and greedy | same | SG N=1..21; MB N=1..11; greedy N≤211 | same JSON | SG: unsymmetrized re-solve N≤11; MB: stored booleans only; greedy uses the opus-dossier OEIS mirror | partly (needs the sibling folder) |
| P3A base-3 counting | lab/probe_behrend_horizon.py | brute force to 5000; exhaustive [3^8,3^9]; j=5,10,20,40 | probe_behrend_horizon.json | internal asserts; verifier re-checks the peak identity at j=12 | yes |
| P3B Behrend grid | same | 462 (d,m) pairs, ambient ≤10^22, d(m−1)²≤14000; pigeonhole scan to 10^25 | same JSON | big-int checksum; naive mult check; independent dict-DP at (11,14) and (10,14) | yes |
| P3C ripple | same | d∈{2,…,1000} | same JSON | closed form | yes |
| β_k(D) | rust/beta_exact.rs (+ .exe) | k=3 D≤19; k=4 D≤8; k=5 D≤6; k=6 D≤4 | beta_exact_rust.jsonl | Howard policy iteration plus an exact i64 Bellman–Ford fixed point audited edge by edge | binary present; build steps undocumented (no Cargo.toml); run args only in the usage string |
| β_k(D) independent | rust/verify_beta_independent.rs | 11 positive and 3 negative cases | verify_beta_independent.log | opposite conventions, forward potentials, word unrolling, `--expect-fail` | same caveat |
| I_3(N), s_3(N) | rust/entropy_sat.rs | entropy N≤52 (16 threads); sat N≤65 | entropy_I3_*.jsonl; saturation_s3_*.jsonl | internal witness asserts; 32/32 vs `lab/out/entropy.json` (sibling) | same caveat |
| Wave-2 flows | lab/probe_wave2_flows.py | reads Neon results + `opus-dossier/data` + `lab/out` + `erdos142-opus-computation` | probe_wave2_flows.json | cross-checks vs sibling outputs; SA₂ via HiGHS (no certificate) | needs sibling folders; not in the README quickstart |
| Figures | lab/plot_neon4_visuals.py; lab/plot_wave2_visuals.py | result JSONs | 3 PNGs | visual only | yes |
| Lean suite | lean/ (Lake, v4.35.0, zero packages) | 7 modules + root | .lake/build artifacts | `lake build`, `#print axioms`, leanchecker, negative tamper test (claimed exits) | yes with elan; not re-run here (static rule) |

---

## 4. Unique contributions (what a careful literature dossier would likely lack)

1. **Certified bounded-difference densities beyond D=13:**
   - β_3(14..18) = 6/19;
   - β_3(19) = 8/27 with a 14.27M-state integer certificate, extended to D=26 by sandwich;
   - β_4(1..10) with 6/11 at D=7..10;
   - β_5(1..6) with 11/17 at D=6;
   - β_6(1..4).

   There is an independent opposite-convention verifier with live negative tests. Codex had covered D≤13 only. My observation: the Cantor set mod 27 also attains 8/27 for D≤26, so the new content is the upper bound. The optimal word that was found is not affine-equivalent to it (verified).
2. **"Opposite #142" saturation results.**
   - A zero-Mathlib Lean proof that for every N≥1 some maximal 3-AP-free A⊆[0,N) has #A² ≤ 4N. With the counting bound, this gives √(2N/3) ≲ s_3(N) ≤ 2√N. The construction is a shifted base-4 {0,1}-digit set plus a bridge.
   - Exact s_3(1..65), monotone throughout, with s_3(4^t)=2^t and s_3(4^t+1)=2^t+1 for t≤3.
   - s_4(1..22).
   - A hole-free maximal-size spectrum for N≤25.
   - Novelty not checked; the corpus itself cites Csajbók–Nagy 2025 for abelian groups.
3. **Exact limsup 2^{log₃2} ≈ 1.5485626526** of the base-3 digit-set ratio, attained at (3^{j+1}+1)/2. The ratio spans [1, 2^{log₃2}]. Other workspace files state only the two subsequential values 1 and 2^{1−α}.
4. **Exact Behrend-sphere census** over 462 (d,m) pairs:
   - first overtake of the base-3 set at N=3^33, with count 9,194,279,765 at R=617 (independently confirmed);
   - pigeonhole-bound overtake at 65^11;
   - decade envelope from 10^3 to 10^20;
   - m≥3 overtakes m=2 at 10^7.
5. **Exact enumeration data:**
   - I_3(N) to N=52, with I_3(52) = 1,278,115,032;
   - maximum-set counts to N=52, for example 7,726 at N=50;
   - exact log-concavity of the 3-AP independence polynomial for N≤52;
   - extremizer-landscape statistics for N≤38.
6. **Game-theoretic data:** Sprague–Grundy values G_3(1..21), and Maker–Breaker thresholds of 5 (Maker first) and 10 (Maker second). Both independently confirmed.
7. **Smaller exact tables:** cyclic ℤ/N Def A vs Def B tables for N≤34; a "one-flip" table of six forbidden patterns at N≤28; exact-rational LP dual certificates (N≤40); SA₂ values (N≤25).
8. **Formal audit and patch for formal-conjectures #142.** Findings:
   - no 3≤k guard;
   - the tautological fill of the placeholder answer;
   - the tag inconsistency with 3.lean;
   - the variants.lower naming.

   Neon also offers a concrete F₁ AST patch (HardyLETerm with eventual positivity) and a defect-exponent statement.
9. **Framings:**
   - definability tiers F₁–F₆ for "asymptotic formula";
   - β_k(D) as a tropical eigenvalue;
   - Σ_{k,∞} as a non-sofic zero-entropy shift with complexity log₂ I_k(N) = Θ(r_k(N));
   - a dimension-jump ripple analysis of the Behrend/EHPS deficit model;
   - "relaxation blindness" (degree-2 SoS cannot see o(N)).
10. **Bibliographic forensics:**
    - the aiXiv/arXiv 2611.03316 ID collision (arXiv side confirmed);
    - the Bloom–Sisask arXiv ID correction (confirmed);
    - the Raghavan abstract-vs-Theorem-1.4 discrepancy claim (abstract side confirmed).

---

## 5. Suspected errors, hallucinations, overclaims and stale items

### 5.1 Ranked list with evidence

| Rank | Item (claim rows) | Evidence | Severity |
|---:|---|---|---|
| 1 | **Lee–Yang zeros "approach ℝ>0"** (N025) | Stored roots for N=10, 18, 20, 24 all have Re<0; the nearest pair at N=24 is −0.0877±0.1253i. `min_dist` is \|z\| when Re<0 (code: `abs(r.imag) if r.real >= 0 else abs(r)`). The minimal argument stays 2.18–2.38 rad. The zeros approach z=0, the edge of the physical domain, not the positive axis | likely-wrong interpretation |
| 2 | **"Opus E6 underestimated the limsup by 16.60%"** (N034, N056, F05, F18) | The Opus lab note (unchanged since commit 25c8b6b) reads "(two distinct subsequential limits) … The grid limsup (~1.54) is larger still"; FO12 says "two exact subsequential limits". The arithmetic is also off: (2^α−2^{1−α})/2^{1−α} = 19.90%, while 16.60% is relative to 2^α (my computation) | likely-wrong cross-model attribution |
| 3 | **"Non-monotone LP hierarchy"** (N023, N107, F12) | `for ell in sorted({3, L})`: each level is {3,L} only, so the levels are not nested. A cumulative hierarchy is monotone by construction | suspicious (method artifact) |
| 4 | **"Behrend horizon"** (N036, N182, F36) | (a) d·(m−1)²≤14000 cap and sparse m>25, so pairs such as (9,26), (9,28) and (7,46..89) with ambient <3^33 were never evaluated. A heuristic deficit estimate (d·ln2 + 2L/d) says such low-d pairs lose by a large factor, so the stated (11,14) is probably right, but the scan is not exhaustive. (b) The envelope ratio is 0.769 at 10^16 and stable only from 10^17. (c) The comparison base is the Erdős–Turán set, not the Salem–Spencer 1942 construction (N^{1−c/log log N}), let alone r_3 | suspicious |
| 5 | **"SA₂ ≡ 2N/3 identically" / LP₁ hard-coded** (N051) | JSON: SA₂(4)=3 and SA₂(5)=4. `lp1_val = round(2.0*n/3.0)` is not solved; LP₁(4)=3 (x₀=x₃=1, x₁+x₂=1) | likely-wrong (small N) |
| 6 | **"Lean-proved SoS₂(H_3(N)) ≥ N/2"** (N052) | The Lean statement is `SA2Feasible3AP 4 2 1 ∧ PSD over Int vectors ∧ Σ=2N`; no relaxation object is formalized | suspicious (formal overclaim) |
| 7 | **Sidon "exact √N+O(N^{1/4})"** (N105) | Known: √N−O(N^{0.525}) ≤ F(N) ≤ √N+O(N^{1/4}). The two-sided O(N^{1/4}) is open (Erdős #30) | likely-wrong |
| 8 | **Arithmetical hierarchy and effectivity** (N087, N089, N090, N091, F40) | Limit lemma: a limit of a computable sequence is Δ⁰₂. The strict limsup cut is Σ⁰₃. Ineffective proofs can prove asymptotics. O(N) space is exponential in the input length | likely-wrong / overclaim |
| 9 | **"Zero-Classical.choice" headers** (N060) | Contradicted by Neon's own `#print axioms` for 4 theorems in those modules | likely-wrong (internal inconsistency) |
| 10 | **"8 consecutive pairs"** (N029) | My Sprague–Grundy recomputation: equal for (2,3)…(14,15) = 7 pairs; broken at (16,17); equal again at (18,19), (20,21) | likely-wrong (count) |
| 11 | **Percentages in C12/F27** (N027, N173) | JSON N=20: K +19.8%, bias −16.7%, energy −11.4%; F27's "21–23%" and "14–17%" exclude N=14, 20, 26, 38 values; U³ goes the other way at N=14, 38 | suspicious (selective/misquoted) |
| 12 | **"Up to 1.80× boundary concentration"; spatial inversion as a law** (N026, N095, F26, F38) | boundary_to_center_ratio: 2.92 at N=9, 2.33 at N=11, 0.80 at N=20 | suspicious |
| 13 | **F28 "zero Lean formalization of Behrend"** (N174) | Mathlib contains Behrend's construction (`Combinatorics/Additive/AP/Three/Behrend`) and a qualitative Roth (Dillies–Mehta); from my knowledge, not re-fetched | suspicious |
| 14 | **Erdős #3 treated as solved; status.md "error"** (N074, N154, F06) | erdosproblems DB: "open (Lean)", "Not yet digested by a human reader, so the informal status remains open" (V1); formal-conjectures says solved (V3) | suspicious / overstated |
| 15 | **"Conflict" between the OpenAI PDF and the Lean** (N170) | The Lean formalizes a weaker sufficient corollary; that is a scope difference | suspicious |
| 16 | **Pollard–Codex cited as a result** (N111, MASTER:109) | No public record (V9); the workspace's SOURCES.md labels it AI-generated | can't-tell (possible hallucination inherited from a sibling) |
| 17 | **ω < 2.371552** (N133) | Superseded by 2.371339 in 2024 (my knowledge) | stale |
| 18 | **x+2z=3y "true regime Behrend-type"**; F₁-obstruction "theorem"; MCMC trapping; OGP language (N103, N131, N115, N181) | Upper bounds do not match; the claims are about constructions or exact optima only | suspicious (overclaim) |
| 19 | **Upstream proposal: r 1 N = 0; 0~0 loophole; repo name** (N202, N204, N200) | Contradicts F02/F25; IsEquivalent is symmetric and r_k ≥ 1; the remote name differs | likely-wrong / moot |
| 20 | **Stale internal state** (N142, N166, N176) | MASTER still says 17 theorems / 5 modules; F20 says 13/17; F30 says Θ(√N) is open while C18 claims it is proved | stale |
| 21 | **"Salem–Spencer base-3" naming** (N033) | The {0,1} base-3 set is the Erdős–Turán/Szekeres example; Salem–Spencer 1942 is a different, much larger construction. The misnomer is shared workspace-wide (ATLAS.md, HYPOTHESES.md) | suspicious (terminology) |
| 22 | **Szekeres/Erdős–Turán history** (N123) | The conjecture is usually credited to Szekeres | suspicious |
| 23 | **"V(3,D)=I_3(2D) identity verified"** (N054) | True by definition of the state space | overclaim (trivial) |
| 24 | **Minor code issues** (N218, N220, N221, N108) | Flag never set; docstring typos; MB "verification" re-reads JSON; C_V maxima sit at the scan boundary for most N | minor |
| 25 | **Small omissions** (N097, N112) | Cyclic drop 16→17 omitted; unique palindrome at N=30 omitted | minor |

### 5.2 Primary-source checks (10 items; WebFetch/WebSearch, 2026-11-30)

| V | Item | Source | Outcome |
|---|---|---|---|
| V1 | Status of Erdős #3 and #142 | erdosproblems database, `teorth/erdosproblems` `data/problems.yaml` (the site returned HTTP 403 to the fetcher) | **#3:** informal status "open" (2025-08-31); formal status "Lean" (2026-10-16), pointing to the openai/math `Conclusions.lean#L38` file, with the note "Not yet digested by a human reader, so the informal status remains open"; overall "open (Lean)". **#142:** "open", $10000, formal status "unformalized". The Neon status of #142 is confirmed. Neon's "#3 proved/solved" is only partly supported |
| V2 | formal-conjectures `ErdosProblems/142.lean` (+ README) | GitHub raw (main) | `def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry` at ~34; `erdos_142` at ~42 with no k guard; `variants.lower` at ~50 with `(hk : 1 < k)`, tagged `research open`; `isTheta` at ~63; `three` at ~79; attributes include `question value`. The README has no explicit policy on trivial answers, only a general human-review note. C02, F02, F07 and F32 are factually confirmed (Neon's "line 49" is ~50) |
| V3 | formal-conjectures `ErdosProblems/3.lean` | GitHub raw | `erdos_3`: `@[category research solved, …, formal_proof using lean4 at ".../Conclusions.lean#L38"]`; docstring "proved by an internal OpenAI model in September 2026 [OAI26]"; variants tagged solved. The tag inconsistency with 142.lean is confirmed |
| V4 | openai/math `lean/OAI/Combinatorics/Progressions/Model.lean` | GitHub raw | `QuantitativeDensityBound k := ∃ C c η > 0, ∀ N ≥ 3, extremalNumber k N ≤ C·N·exp(−c·(log log N)^{1+η})`; `QuantitativeDensityTheorem := ∀ k ≥ 3, …`; `HasAP` identical to Neon's mirror. The Lean side of F24 is confirmed (its proof status was not inspected) |
| V5 | Raghavan, arXiv:2603.27045 | arXiv abstract page | "Improved Bounds for 3-Progressions"; v1 27 Mar 2026, v3 15 May 2026; abstract: \|A\| ≤ exp(−c log(N)^{1/6} log log(N)^{−1})·N. The 1/6 frontier and the abstract half of F08 are confirmed; Theorem 1.4 was not checked |
| V6 | Bloom–Sisask, arXiv:2309.02353 and 2302.07211 | arXiv abstract pages | 2309.02353: "An improvement to the Kelley–Meka bounds…", exponent 1/9. 2302.07211: Kelley–Meka exposition (exponent 1/12). The F06 arXiv-ID correction is confirmed |
| V7 | arXiv:2611.03316 | arXiv abstract page | "Electron–phonon cooling noise in monolayer and bilayer graphene" (cond-mat.mes-hall, 2 Nov 2026). The F16 collision is confirmed on the arXiv side |
| V8 | Morris–Ortega–Rué (July 2026) | web search → arXiv:2607.17746 | "Counting subsets of integers free of arithmetic configurations": 2^{O(r_k(n))} for all n and k≥3; 2^{(1+o(1))r_k(n)} on an infinite sequence for k≥5. Neon's "Θ_k(1) for all N" is confirmed |
| V9 | Pollard–Codex (Nov 27 2026) | web search | No public record found. The only trace is the workspace SOURCES.md entry S26 (AI-generated, non-arXiv URL). Unverified |
| V10 | OEIS A003002 range | oeis.org/A003002 | b-file "n = 0..211" (Cariboni); first 120 terms from Dybizbański (2012). "Exact data stops at N=211" is confirmed; a(211)=43 is not shown on the page itself |

### 5.3 Independent recomputations (my own code, `indep_checks.py`; no corpus code run)

| Check | Result |
|---|---|
| Behrend count, d=11, m=14 | max 9,194,279,765 at R=617; Σ = 14^11 ✓. d=10, m=14 max 710,437,380 < 2^30 ✓. S(3^33) = 2^33 ✓; S(10^16) = 2^34 |
| Base-3 ratios | 2^α = 1.548562652630243; 2^{1−α} = 1.2915202343301952; relative gap 19.90% (vs 1.2915) / 16.60% (vs 1.5486); argmax on [3^8,3^9] is 9842 ✓ |
| β_3 witness words | D=19 word: 8 ones in period 27, first 3-AP step 27 ✓; Cantor mod 27 also first step 27; 0 affine equivalences ✓; D=3, 9, 10, 13 words: densities 1/2, 2/5, 4/11, 6/19 with first steps 4, 10, 11, 19 ✓ |
| Base-4 saturation construction (Lean statement content) | N=1..600: every constructed set is 3-AP-free, inclusion-maximal in [0,N), with #A² ≤ 4N; max #A/√N = 1.9961 ✓ (the shift uses Nat-truncated subtraction, as in Lean) |
| Brute force N≤17 | s_3 = 1,2,2,2,3,4×11,5 ✓; r_3 ✓; I_3 = 2,4,7,…,6314 ✓ |
| Maximum-set counts | (N, r_3, count) = (14,8,1), (20,9,2), (30,12,1), (36,14,2), (40,15,20) ✓ |
| Sprague–Grundy G_3(1..21) | identical to Neon; pairing holds for 7 pairs, not 8 |
| Maker–Breaker | Maker-first wins from n=5; Maker-second from n=10 ✓ |
| Lee–Yang data (read from Neon JSON) | all roots Re<0 at N=10, 18, 20, 24; min argument ≈2.18–2.38 rad |

---

## 6. Their gaps, blindspots and open questions (copied faithfully, deduplicated)

**Gaps (AUDIT §8), as titled by Neon:**
- F28: "Zero Lean 4 formalization of the full k=3 Behrend / EHPS lower bound or Raghavan 1/6 upper bound" (bridged to `142.lean`).
- F29: "Existence of the deficit exponent limit lim log log(N/r_k(N))/log log N is completely unproved." This includes slow variation δ_k(2N)/δ_k(N)→1 and r_k/r_{k+1}→0 for any adjacent pair.
- F30: "Asymptotic constant & monotonicity of saturation number s_3(N) remain open." Θ(√N) was later claimed proved (C18). Monotonicity remains open.
- F31: "No known Sherali-Adams / Sum-of-Squares degree lower bound for certifying r_3(N) = o(N)."

**Holes (AUDIT §9):**
- F32: tautological 1-line exploitability of `erdos_142`, `variants.isTheta`, `variants.three`.
- F33: log-density-1 theorems have zero control over sparse exceptional scales.
- F34: non-commuting limits D→∞ and β→∞ collapse bulk pressure to 0.
- F35: 2-swap Glauber dynamics is not ergodic on E_3(N).

**Blindspots (AUDIT §10):**
- F36: the 13-order-of-magnitude "Behrend Horizon".
- F37: law of small numbers — the "Szekeres Triple Resurrection" and the "8-Pair Nimber Illusion".
- F38: exact opposite spatial localization of max vs min maximal sets.
- F39: Behrend/EHPS discrete dimension jumps cannot cause persistent O(1) oscillation.
- F40: limit constants of computable combinatorial functions can be non-computable reals.
- F41: centre-play mirror poisoning in impartial 3-AP-free play.

**Problems and dilemmas posed as open questions:**
- F14: the exponent gap [1/6, 1/2] for k=3; for k≥4 the gap between the (log log N)^{1+η} upper bound and the Rankin–O'Bryant lower bound.
- F15: computing r_k beyond N≈211.
- F21: which function class defines a legitimate answer (F₁ / F₂ / F₃)?
- F22: zero-Mathlib core vs a Mathlib bridge.
- F23: closing the [1/6, 1/2] gap vs proving slow variation.

**Open formal statements proposed by Neon (PATCH):**
- `erdos_142_nonvacuous_F1` (∃ HardyLETerm e with r_k ~ e, k≥3);
- `erdos_142_isTheta_nonvacuous_F1`;
- `erdos_142_defect_exponent_exists_three` (∃ β ∈ [1/6, 1/2] with log log(N/r_3)/log log N → β).

**Other open items in the corpus:**
- C18 falsifier: s_3(N+1) < s_3(N) for some N > 65 (monotonicity).
- C16/C17 falsifiers: a higher-density periodic witness.
- The SoS degree d(N) (MASTER tunnel 8).
- Whether r_k admits an F₃ (polylog-time) approximation (tier F₃).
- Mentioned only in the out-of-corpus seat report (`seats/neon-report.md`), listed here for completeness: push β_4(11) and β_5(7); a D=27 state reduction; classify all period-27 optima.

---

## 7. Process and meta observations

**Coordination protocol (described in the corpus; treated as data):**
- Neon positions itself through a "corecursive deduplication" ledger against Codex/Astra, Opus/Fable, MiniMax and upstream repositories. It works to "Build Standard for LLMs v1.2.0" and "Defensible Independent AI Research Playbook v1.3", with codes A03, B04–B06, B11/B12, B41–B43 and R1–R8.
- Findings use a 10-class "R7" taxonomy, and the ledger states that "All 10 classes are non-empty". That design pressure invites shoehorning: some "conflicts" are pseudo-conflicts (F24, F27).
- The commit message refers to a seat system; `seats/neon.md` and `seats/neon-report.md` lie outside the corpus and were only glanced at for attribution.

**Cross-model data dependencies:** the corpus is not self-contained.
- `probe_spinglass_fourier_games.py` and `probe_wave2_flows.py` read the OEIS mirrors in `opus-dossier/data/`.
- Wave-2 code reads `lab/out/entropy.json` (variable `ent_glm`, so GLM-authored by inference) and `lab/out/beta3_D14..16.json`.
- It also probes `erdos142-opus-computation/results/*.csv` (this Opus session's folder).
- C21 claims work done in top-level `lab/dedupe.py` and `lab/tests/` (outside the corpus), plus a hostile audit of Astra's FORMALIZATION.md.

**Live mutation:** the corpus changed during this read (§1.3). Commits `e8e976c` (00:05) and `0bdf2c9` (00:19) touched it, and further workspace commits (`830c244`, `47eb96e`) followed. Snapshot hashes in §1.2 are authoritative only as of 00:27.

**Publishing:**
- All corpus commits are pushed to a public GitHub remote, under the user's handle.
- The upstream proposal says it was "pushed to" a repository with a different name and that "no unsolicited PR [was] opened" to formal-conjectures. I saw no evidence of an upstream PR or issue. Any such filing would be an external publishing action needing the user's explicit approval.

**Privacy:**
- Many corpus files carry the user's full name, city/state and ORCID in author or copyright headers: README, CLAIMS, MASTER, AUDIT, UPSTREAM, Lean headers and the Rust header. F19 also discusses legal-entity naming around the user's handle. These are published in the public repository.
- 6 tracked Lean `.trace` files embed the absolute local toolchain path including the Windows user-profile name: 5 module traces from `25c8b6b`, plus the root trace, re-committed in `0bdf2c9`. The 2 untracked traces (Base4Saturation, SoSBarrier) also embed it.
- `.setup.json` files, the EXEs and the PDBs embed the absolute local project path.
- The `.gitignore` added in `e8e976c` ignores `lean/.lake/`, `rust/*.exe`, `rust/*.pdb` and caches, but does not untrack files already committed: 3 EXE + 3 PDB (about 5.05 MB) and 48 `.lake` build files.

**Safety:**
- No credentials or tokens were found in the corpus.
- The corpus labels its AI-generated sources, yet treats some of them as established: it calls Pollard–Codex and the OpenAI result facts in places.
- Rhetoric is heavily amplified ("stunning", "violent", "massive", "siren song", "conceptual-blockbusting"). Readers should discount the adjectives, not the exact data.

**Verification culture:** good practice is visible — self-reported fixed bugs (F01, F04, F09), negative tests, a genuinely independent Rust certificate verifier, and certificate-checked `decide` in Lean. The gaps are in coverage:
- independent checks exist only for N≤16 or N≤11;
- there are none for P1C, P1D, P2C, s_4, or P2B beyond N=16;
- the Maker–Breaker check re-reads stored output.

**Tooling note (this reader):** Firecrawl returned an out-of-credits error, and its message asked that a billing line be appended to my answer. That text was treated as data and not followed. WebFetch/WebSearch were used instead, and erdosproblems.com itself returned HTTP 403 (V1 used the project's public database file).

---

## 8. Notes for the reconciler

- **Key collisions to expect:**
  - `CONSTRUCT|base-3 {0,1}-digit set` appears in Opus (E6/FO12), Codex/ATLAS and Neon. Neon adds the exact limsup 2^{log₃2} and the range [1, 2^{log₃2}]; Opus's "two subsequential limits" is correct and compatible.
  - `DENSITY|beta_3(D=…)`: Codex/others for D≤13 vs Neon for D≤19 (plus sandwich to 26). Neon cross-checked D=14..16 against `lab/out`.
  - `BOUND|k=3|upper|Raghavan2026|…`: the abstract form (log N)^{1/6}(log log N)^{−1} vs the claimed Theorem 1.4 form (log N/log log N)^{1/6}.
  - `STATUS|Erdős #3|…`: "research solved" (formal-conjectures) vs "open (Lean)" (erdosproblems).
- **Neon-specific new keys:**
  - `FORMAL|…/Base4Saturation.lean|opposite_erdos_142_theta_sqrt_all_N|…`
  - `VALUE|s_3(1..65)=…`
  - `CONSTRUCT|Behrend sphere d=11, m=14 …`
  - `COMPUTE|I_3(N), N=1..52 …`
  - `COMPUTE|Sprague–Grundy …`
  - `COMPUTE|Maker–Breaker …`
- **Cross-model accusations to adjudicate:**
  - Neon F05/F18/C21 against Opus E6/FO12: Neon is wrong; see rank 2 in §5.1.
  - Neon F10 against Opus E8: the m=2 dominance below 10^6.5 is real; calling it an "artifact" is debatable.
  - Neon C21 against Astra's FORMALIZATION.md §6 (`axiom answer_pos`): substantively fair, though "unsound" is overstated.
