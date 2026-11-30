# X · Cross-model read: the other Claude Opus session's dossier (`opus-dossier/`)

- **Reader:** this Opus session, acting as a read-only cross-model reader. Everything here comes from static reading.
- **Corpus:** `<project root>/opus-dossier/` (60 files).
- **Snapshot:** 2026-11-30 00:28 PST. Repo HEAD was `830c244` (local) and `origin/main` was `65ef245`. The last commit touching the corpus was `d987d4d` (00:23:54 PST, "opus lane round 3: trusted-build status, G75…, G76…").
- **Moving target.** The corpus changed twice while I was reading it: `626b878` added round-3 §5b, G73–G74 and the support-request file, and `d987d4d` added G75–G76 and §7. Hashes below are from the final snapshot.
- **Rules kept:**
  - Nothing in the corpus was edited, moved, renamed, deleted or run.
  - No code from another model was executed.
  - No git writes. I only read `git log`, `status`, `reflog`, `show`, `ls-files`, `for-each-ref` and `cat-file`.
- **Extra static checks** (grep and read only), against the local `formal-conjectures` checkout that the corpus says it built against (`<project root>/../../ANTIGRAVITY/formal-conjectures`, HEAD `b33be91`, toolchain `leanprover/lean4:v4.33.1`) and its pinned Mathlib. I also used our own note `14_openai_2026_quasipolynomial_preprint.md`, but only for the OpenAI `Model.lean` definitions.
- **Web checks:**
  - Firecrawl was unavailable (out of credits), so I used WebFetch instead.
  - `erdosproblems.com` returned HTTP 403, so I used the `teorth/erdosproblems` database YAML as the next-best primary source.
- **Privacy.** The corpus contains the user's identifying details and a third party's e-mail address (see §7). None of them are reproduced here.

---

## 0. Bottom line

1. **What the corpus is.**
   - Three dossier rounds (`DOSSIER.md`, `DOSSIER_ROUND2.md`, `DOSSIER_ROUND3.md`) and a delegated source audit (`round2/SOURCE_AUDIT.md`).
   - Four Lean files plus build logs, and three Python labs with their results.
   - OEIS b-files, and 33 third-party captures (arXiv, Zenodo, Project Diderot, openai/math, LeanAPAP).
   - It was produced between about 21:20 PST on 29 Nov and 00:24 PST on 30 Nov 2026.
   - It self-identifies as Claude Opus 5.5 ("Fable/Opus seat") running inside Antigravity, with Antigravity subagents.
2. **What the vacuity finding actually proves.**
   - `lean/Opus142Vacuity.lean` proves only reflexivity facts: `r ~ r`, `∃ f, r ~ f` and `r =Θ r`. They are proved about a **verbatim local copy** of the upstream definitions.
   - It never references the upstream `Erdos142.erdos_142` or its `sorry`-valued `answer` definitions.
   - The "vacuity" is formal-conjectures' documented `answer := sorry` convention for value questions. Upstream `AGENTS.md` (lines 39–41) says "A tautological value is not a mathematical solution". The lane itself downgraded the finding in round 3 (G68).
   - The same file also contains real, kernel-checked lemmas about the upstream extremal function: subadditivity (`maxCard_add_le`) and the ℕ-form sparse-defect inequality (`sparse_defect`).
   - On static reading it **would compile** under the recorded toolchain. Every Mathlib name it uses exists in the pinned Mathlib, including the 2026 renames `Set.mem_ofPred_eq` and `Finset.card_insert_of_notMem`.
3. **The bridge.** `lean/Opus142Bridge.lean` is a sound-looking **conditional** theorem: `QuantitativeDensityTheorem` (a copy of OpenAI's definition) implies formal-conjectures' `erdos_142.variants.lower` for all k > 1, with an adversarial proof that the statement fails at k = 1.
   - It cannot yet be linked to OpenAI's real proof term.
   - The two libraries are on different toolchains (v4.33.1 and v4.34.1).
   - The trusted build of openai/math is still "in progress" (placeholders in round 3 §7).
4. **The mathematics checks out.** I re-derived O1, O1′, N02, the O3 unlock table, O6, O4, P1 and P2, and found them correct. They are elementary, and the lane says they may be folklore.
5. **Overreach.** Three places overreach:
   - the O5 generalisation ("greedy/inductive constructions cannot be asymptotically optimal");
   - two logic statements in round 3 §5b (Π₁ sentences *can* be independent of ZFC; the "uncanny inversion" contradicts the lane's own table);
   - the "prize inversion" angle, which the site database does not support.
6. **Literature claims hold up.** Every literature claim I checked against a primary source matched: Raghavan's v3 abstract and dates, the EHPS abstract, MOR, the OEIS b-file range and the Ergezer link, Kıral's Zenodo record and MD5, and formal-conjectures #8740 and #8176. I found no invented citations.
7. **Process.** These are the most consequential process items:
   - a public git history rewrite and force-push on a shared multi-agent repo;
   - an erratum e-mailed to a paper author from the user's personal address under the user's name;
   - an upstream GitHub issue filed from the user's account;
   - personal data (the user's, and a third party's e-mail) committed to a public repo.
   - All were done under a blanket "do all recommendations" instruction.

---

## 1. Inventory

### 1.1 Files (final snapshot; local time, PST)

| # | Path (relative to `opus-dossier/`) | Bytes | Last write | SHA-256 | Git | Attribution (evidence) |
|---|---|---:|---|---|---|---|
| 1 | `.gitignore` | 250 | 2026-11-29 23:44:32 | `a74f2b6a0dc7b2af132c98a101d53303c51c7498d87553fc5cef29ffdccb2b2e` | tracked | Opus lane: commit `bfd254b` "opus lane: stop tracking third-party PDFs…" |
| 2 | `data/b003002.txt` | 1365 | 2026-11-29 21:26:08 | `6efd1e6a5cb92fe76610b089d1b289628038e3b503873b52e4979cb1e499d971` | tracked | Third-party OEIS b-file (A003002, n = 0..211; OEIS credits F. A. C. Cariboni). Downloaded by the lane (inferred from DOSSIER §1 "b-files saved in data/") |
| 3 | `data/b003003.txt` | 872 | 2026-11-29 21:26:08 | `d6c2fd25967bbaaf9637432270232aaf6edc282794daa2c94e45c1d4d3e87337` | tracked | Third-party OEIS b-file A003003 (n ≤ 142); downloaded by the lane (inferred) |
| 4 | `data/b003004.txt` | 686 | 2026-11-29 21:26:09 | `4411f3d82de622fa845981dd773793aa65989f7d5b7b02e94f54a93af451f310` | tracked | Third-party OEIS b-file A003004 (n ≤ 115) (inferred as above) |
| 5 | `data/b003005.txt` | 910 | 2026-11-29 21:26:09 | `4049431372f639f2589a84a280680fe439998eb228b79d25c738e57c54b15bba` | tracked | Third-party OEIS b-file A003005 (n ≤ 147) (inferred as above) |
| 6 | `DOSSIER_ROUND2.md` | 17490 | 2026-11-29 23:44:14 | `99d96b8adb08b77e3d4027c5a25ca80e096decc09c551a7cb39adfbe22d3d5ce` | tracked | Self-declared "Seat: Fable/Opus (Claude Opus 5.5 via Antigravity)"; commit `2fb1040` "opus lane round 2" |
| 7 | `DOSSIER_ROUND3.md` | 12524 | 2026-11-30 00:23:52 | `7d2953eb96ed84c9ab965f569065bf8b9a5d86743b4b36317977b037fa892793` | tracked | Self-declared "Seat: Fable/Opus"; commits `a25d18d`, `fc8e00c`, `626b878` and `d987d4d` (all "opus lane"). **Changed during this read** |
| 8 | `DOSSIER.md` | 30960 | 2026-11-29 21:41:05 | `487fe7d7d4c8003238ee31377af81e9b8785641598f0f9dd2ab7b4ffe87a4974` | tracked | Self-declared "Prepared by: an AI research assistant (Claude Opus 5.5 lane, inside Antigravity)", plus the AI disclosure in §14. It entered the repo through the joint atlas commit `25c8b6b`, whose message is generic |
| 9 | `lab/erdos142_lab.py` | 14527 | 2026-11-29 21:31:11 | `35bd1a267531bcb85dfec1b121ed771a462f89f1317ed74b611bb517bcb15387` | tracked | Opus lane: docstring "independent computational lab (opus-dossier)"; DOSSIER §13 |
| 10 | `lab/half_extension_rerun.json` | 48052 | 2026-11-29 21:27:52 | `edf5b8fbccf771e13b7463371f8bcd4d77caece2c75cbda0cafca7e9eb2b1124` | tracked | Output of the **Codex lane's** `half_extension.py`, re-run by the Opus lane. Byte-identical to the root `half_extension.json` (I verified the SHA-256) |
| 11 | `lab/lab_results.json` | 23395 | 2026-11-29 21:32:07 | `383e7cb30b7d141eb5daf5fb94e1632ac5b259b75fee03a5727a15a0371da429` | tracked | Output of #9 (it is the `OUT` path, and the content matches) |
| 12 | `lab/lab_stdout.txt` | 10279 | 2026-11-29 21:32:07 | `f5506473aad7271214cefc4ba7b6e6726a49a72426f1ad7f89eed2ce45794ace` | tracked | Stdout of #9; each experiment is truncated to 1500 characters (inferred) |
| 13 | `lab/round2_lab.py` | 3924 | 2026-11-29 23:34:02 | `f4e564a64c262217e2e863208a33ad09f2eae2a4b842b4642c2d61ae03c2a46a` | tracked | Opus lane, round 2 (ROUND2 §2, §8) |
| 14 | `lab/round2_results.json` | 2300 | 2026-11-29 23:34:39 | `a7ef78454fd45d5cc7f2bc50195741112314bf3e337a225a8f22367162feef81` | tracked | Output of #13 |
| 15 | `lab/round3_lab.py` | 2128 | 2026-11-29 23:53:54 | `d47a653daa3c46cc52ecd1ce9dcde0c14b0cdc42e8d49e02e7ec7a00a4715cb5` | tracked | Opus lane, round 3 (ROUND3 §1) |
| 16 | `lab/round3_results.json` | 4058 | 2026-11-29 23:53:55 | `4699f4e1289c4e0dae17d11484415d7ff181dac4535e168825ad77d9c5bd7d03` | tracked | Output of #15 |
| 17 | `lean/bridge_output.txt` | 1186 | 2026-11-29 23:53:52 | `4856469b6ee7e31224ed157489f6f8d2d52bad71fffb67767a9c715bedb0d885` | tracked | Build log of #19. It records the command, the date, exit 0 and the source SHA-256, which matches #19 |
| 18 | `lean/lean_output.txt` | 659 | 2026-11-29 23:35:37 | `22384da8fa18568d5f5ee488ace5f33507c85eaab3d187ffbe29ec8fcccab29a` | tracked | Build log of #20 (7 axiom lines, `exit=0`; no command or toolchain line) |
| 19 | `lean/Opus142Bridge.lean` | 12170 | 2026-11-29 23:53:23 | `c21050348e9e80efcdbb1f4e290d8406c2670403b2334410654e5c7e9e09a06d` | tracked | "Drafted by an AI agent (Antigravity subagent)" and "independently rebuilt" by the lane (ROUND3 §5). Definitions are copied from formal-conjectures `b33be91` and openai/math `3344da59` (both Apache-2.0) |
| 20 | `lean/Opus142Vacuity.lean` | 8965 | 2026-11-29 23:33:23 | `8cb08a7e9fcfcedfb416bb74fb21d8e206a9188139c686cf89d98bfcbd9d2ef6` | tracked | Opus lane (header "Opus dossier — Erdős #142 vacuity witness"). The upstream definitions are copied verbatim; I confirmed this against the local `AP/Basic.lean` |
| 21 | `lean/Opus142Variants.lean` | 4523 | 2026-11-29 23:35:54 | `53c811186dd6484a898d5b48e8d24c3f7ad9fd7d980278a13b3d6611c92cf00d` | tracked | Opus lane, round 2 |
| 22 | `lean/tamper_output.txt` | 298 | 2026-11-29 21:40:26 | `9ea7f9b3370c28800682091e6cf40ba27b57d889c465979a9b4354e11f9067fe` | tracked | Build log of #23 (expected failure, exit 1) |
| 23 | `lean/TamperMustFail.lean` | 427 | 2026-11-29 21:39:54 | `d15c3ff8fc6e62b8e2f0a8f9ec8f23cbca67e945723296c47df5804c7a41c808` | tracked | Opus lane, round 1 (negative control) |
| 24 | `lean/variants_output.txt` | 223 | 2026-11-29 23:36:20 | `b275efdda79ac956adf41ab89d00497110e03f7a4802eb272ff80dfbe4ba9e13` | tracked | Build log of #21 |
| 25 | `MANIFEST.sha256` | 6941 | 2026-11-29 23:56:03 | `a4557e92b211b52d0b7aa87725d5c63cd910565d0be3673c721a29bcae5ce0bc` | tracked | Opus lane (inferred; DOSSIER §15; last commit `a25d18d`). **Stale**, see §1.2 |
| 26 | `round2/SOURCE_AUDIT.md` | 37119 | 2026-11-29 23:42:26 | `7558b15b3b4d58e4a0a6c5b6ee6ad32e15c25253a6d2f5fc1986ed291b8f1e34` | tracked | Self-declared "Auditor: Opus-dossier round-2 subagent (AI)" |
| 27 | `round2/sources/apap_blueprint_home.html` | 10341 | 2026-11-29 23:37:22 | `e982ba0c9d391c66e442ddba86b3e258b04a661339defe3de22a02367959ecce` | ignored (local-only) | Third-party: LeanAPAP site capture |
| 28 | `round2/sources/apap_blueprint_home.html.txt` | 4933 | 2026-11-29 23:37:39 | `2cf9d429d494eefd9493ed6cc1edcf7b07d925f213006b3a794cccc7c0943fd5` | ignored | Lane-made text extraction of #27 (inferred) |
| 29 | `round2/sources/apap_HEAD.tar.gz` | 107069 | 2026-11-29 23:37:22 | `e21ccb3a13d2b962db952c53b30699c4b4ef8d6d0f3699820d3f657aaf7709b5` | ignored | Third-party: codeload tarball of LeanAPAP `b401f6e` (per SOURCE_AUDIT §0). I did not open it |
| 30 | `round2/sources/apap_README.md` | 5107 | 2026-11-29 23:37:21 | `7db39afabee47ef0255003c29cdaec242f370a1fc40bb4e23d57e40fc7260be1` | tracked | Third-party: LeanAPAP README at `b401f6e` |
| 31 | `round2/sources/bls_1605.03172_abs.html` | 42241 | 2026-11-29 23:32:25 | `1c1211c020bea14d71a662cc8cfa9208f166a3b3aed525ff898f62206f55d184` | ignored | Third-party: arXiv abstract page (Balogh–Liu–Sharifzadeh) |
| 32 | `round2/sources/bls_1605.03172_abs.html.txt` | 5700 | 2026-11-29 23:32:31 | `11120cfc51bccc6c5a82bfbec054f0f433e3a220c3f68975d73849c105c001c4` | ignored | Lane extraction of #31 |
| 33 | `round2/sources/bls_1605.03172.pdf` | 310235 | 2026-11-29 23:32:25 | `dc7a8c002ca3dbfde1b8af22616f2e4339aad90485cfdf9f2c2bd311c0f46310` | ignored | Third-party arXiv PDF (arXiv non-exclusive licence per ROUND3) |
| 34 | `round2/sources/bls_1605.03172.pdf.txt` | 54415 | 2026-11-29 23:32:32 | `ddc2ae21f7e48cb73fe053aa261283aa444cb34fad90b2be83737a07e2d4508a` | ignored | Lane pypdf extraction of #33 (SOURCE_AUDIT L7) |
| 35 | `round2/sources/kiral_zenodo_24643030_record.json` | 4956 | 2026-11-29 23:32:23 | `9bfc062b5ce312b5dbb6b39b9db1ec8f2b105d036609f751f87b6f5d8fd3c3e8` | tracked | Third-party: Zenodo API record |
| 36 | `round2/sources/kiral_zenodo_24643030.pdf` | 464255 | 2026-11-29 23:32:10 | `79ff82a899e22253415159978d0403b7bc501bf7935f60975ebe7fdc7a7b972a` | ignored | Third-party (CC-BY-4.0). Its MD5 `e5b77ae3…1517` matches Zenodo (I recomputed it) |
| 37 | `round2/sources/kiral_zenodo_24643030.pdf.txt` | 39622 | 2026-11-29 23:32:31 | `1a8dcd2b2dc9d4667f49c544355c05fc2ee2317856c6224a25ce49c7cffcb497` | ignored | Lane extraction of #36 |
| 38 | `round2/sources/mor_2607.17746_abs.html` | 40365 | 2026-11-29 23:32:25 | `ec0ec5d5c19754f91f4cd10925bbea89df8542f461a650ac63b37066a832e0bf` | ignored | Third-party: arXiv abstract page (Morris–Ortega–Rué) |
| 39 | `round2/sources/mor_2607.17746_abs.html.txt` | 4983 | 2026-11-29 23:32:31 | `52e112b945c6d86d410fb5dd8f938a789de667129ee90badc2660e22bf258655` | ignored | Lane extraction of #38 |
| 40 | `round2/sources/mor_2607.17746v1.pdf` | 485179 | 2026-11-29 23:34:52 | `7f4f83283886b8bbf8863922499a02b3c8ff8f4a85881c43e6466301fb121411` | ignored | Third-party arXiv PDF |
| 41 | `round2/sources/mor_2607.17746v1.pdf.txt` | 96451 | 2026-11-29 23:34:54 | `697775e3b269b329238c246f7dd05f92a06c7a8f00e2d33532a5352189fd9204` | ignored | Lane extraction of #40 |
| 42 | `round2/sources/pollard_codex_diderot.html` | 35696 | 2026-11-29 23:32:25 | `361586df8eabe1831dbf44e962d0aeb52c2c04a63c7c4c9138c32c37e365e943` | ignored | Third-party: Project Diderot page |
| 43 | `round2/sources/pollard_codex_diderot.html.txt` | 1515 | 2026-11-29 23:32:31 | `29a02ff9bd0ac71f841ef57704c9a3e4a78cd955f9e090200fb00192c7d0bbbb` | ignored | Lane extraction of #42 |
| 44 | `round2/sources/pollard_codex_manuscript.pdf` | 208816 | 2026-11-29 23:34:51 | `c456b1affff8b8b682e03998a18ea4f0e33c5d7b1d8738c9badb219ff4051de0` | ignored | Third-party (CC BY 4.0 per the Diderot page) |
| 45 | `round2/sources/pollard_codex_manuscript.pdf.txt` | 14917 | 2026-11-29 23:34:53 | `ff8aa32bda09dd83583e2b4914adf36ac23dbdbfe2056ddcaf36f295362d0804` | ignored | Lane extraction of #44 |
| 46 | `round2/sources/pollard_codex_progression-free-counting.tex` | 17879 | 2026-11-29 23:34:51 | `f93ae5c49575c373d90edcf50297627b52f51dfa6363dbbd9e5d67e81eb1618b` | ignored | Third-party: GitHub raw `.tex` file (commit `5ee1cc5`) |
| 47 | `round2/sources/raghavan_2603.27045v3_abs.html` | 37652 | 2026-11-29 23:32:24 | `e96be325ff5f399704d5d33e5d3771860917d1e6a5b4b34a8e59af1834b9282c` | ignored | Third-party: arXiv abstract page |
| 48 | `round2/sources/raghavan_2603.27045v3_abs.html.txt` | 4241 | 2026-11-29 23:32:31 | `9b49013bfa35acc4eccfc66cbb5c1eadca960fa391b5f7e7026fecf0c1716deb` | ignored | Lane extraction of #47 |
| 49 | `round2/sources/raghavan_2603.27045v3.html` | 725232 | 2026-11-29 23:32:24 | `1ffc1cc5028d64fe2f87b8f8cf03203254185dd34d56325d73aa3fc97237c5b5` | ignored | Third-party: arXiv HTML version |
| 50 | `round2/sources/raghavan_2603.27045v3.pdf` | 433044 | 2026-11-29 23:32:24 | `16831d9941682ed10e2f01ecb3b7448d213a32640e9a12fc2508ba6698337edc` | ignored | Third-party arXiv PDF (arXiv non-exclusive licence per ROUND3) |
| 51 | `round2/sources/raghavan_2603.27045v3.pdf.txt` | 53538 | 2026-11-29 23:32:31 | `75b2c207d654279f38368c6bc790e9c556c5a95f61b99b6721264c32eb790783` | ignored | Lane extraction of #50 |
| 52 | `round3_GITHUB_SUPPORT_REQUEST.txt` | 1793 | 2026-11-29 23:57:33 | `a716f667b8f79363295feb2c397d98bec4c1824542351017fff43bdf5180a0a8` | tracked | Opus lane: commit `626b878`; G74. It names the user's account (not reproduced) |
| 53 | `sources/lean__ComparatorChallenges__ErdosReciprocal.json` | 344 | 2026-11-29 21:21:18 | `fc7ad13638f1f8aa6eca513e64c871a533a0b07a3b0eadd4ada0df6585eb4a2d` | tracked | Third-party openai/math `3344da59` comparator configuration |
| 54 | `sources/lean__ComparatorChallenges__ErdosReciprocal.lean` | 626 | 2026-11-29 21:21:18 | `0df84b7d562a557f7bfc540d4c117f66c5352c564bf8e3b5f5f6d0d504ffbc3f` | tracked | Third-party openai/math challenge statement |
| 55 | `sources/openai_Progressions_Main.lean` | 8258 | 2026-11-29 21:23:13 | `381ddc525bb1dce23b1b99c94fbc890ba7f017fdeaa3b6ef9a95da1982507570` | tracked | Third-party openai/math (import list only) |
| 56 | `sources/openai_Results_Basic.lean` | 4868 | 2026-11-29 21:23:31 | `adcc0fdbfb9b3dd1c9f34f2f5edcab9f0b541b0153796329456d72fd89bcd4ba` | tracked | Third-party openai/math |
| 57 | `sources/openai_Results_Conclusions.lean` | 1743 | 2026-11-29 21:23:31 | `db1b84d9dfc899abaf754be06c83fe99bc999d29556b6d3ef431b3607c89d603` | tracked | Third-party openai/math (`manuscriptQuantitativeDensityTheorem`) |
| 58 | `sources/openai_Results_Reciprocal.lean` | 3698 | 2026-11-29 21:23:31 | `c96f909b4e6a41466ef6e758b28848841453923bfdfc38c349a2e1f835ec5341` | tracked | Third-party openai/math |
| 59 | `sources/preprints__Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026__paper.pdf` | 1510724 | 2026-11-29 21:21:19 | `481eaf7730dc4d581e5270cc4d514c6ee2ec386d5af643cf914e20b4d00c59be` | ignored | Third-party OpenAI preprint. Our note 14 confirms it is byte-identical to the GitHub original |
| 60 | `sources/quasipoly_AP_paper.txt` | 679548 | 2026-11-29 21:22:03 | `93144d49f6a5ad8c9569315abd148be6e520de7ff697ae5b3079f8885ce21f92` | ignored | Text extraction of #59 (inferred lane-made) |

### 1.2 Integrity checks I ran (hashing only)

- **`MANIFEST.sha256` is stale.** It lists 58 paths. All but one hash match. The exception is `DOSSIER_ROUND3.md`: the manifest records `4c4d0abf…d6d1`, while the file is now `7d2953eb…2793`. The file was edited after the manifest at 23:57, 00:10 and 00:23. `round3_GITHUB_SUPPORT_REQUEST.txt` is not listed at all.
- **The half-extension re-run is byte-identical.** `lab/half_extension_rerun.json` has the same SHA-256 as the root `half_extension.json` (`edf5b8fb…`), as the dossier claims.
- **The bridge log matches its source.** The SHA-256 recorded in `bridge_output.txt` equals the current `Opus142Bridge.lean`.
- **The Kıral PDF matches Zenodo.** Its MD5 is `E5B77AE3ACD2DEE70B9712ED875C1517`, which equals the Zenodo checksum. The record JSON and the live record show a single file.
- **The local-only sources really are local-only.** The 25 git-ignored source files are exactly the 25 paths in the support request.

### 1.3 Attribution summary

- **Self-declared author.** "Claude Opus 5.5 lane, inside Antigravity" (DOSSIER L4 and §14), seat "Fable/Opus" (ROUND2 L3, ROUND3 L3).
- **Delegated agents:**
  - "Opus-dossier round-2 subagent (AI)" wrote SOURCE_AUDIT (L3).
  - "Antigravity subagent" drafted the bridge, which the lane then "independently rebuilt" (Bridge header; ROUND3 §5).
- **Git evidence.** Every commit is authored under the user's own GitHub identity, so git authorship cannot tell the models apart. The round-2 and round-3 commits carry "opus lane" message prefixes. The round-1 files entered through the joint atlas commit `25c8b6b` ("feat: Erdos #142 joint fixed point atlas v0.1.0").
- **Third-party content.** 37 of the 60 files are third-party material or text extractions of it: 33 captures and extractions (arXiv, Zenodo, Diderot, GitHub/openai/math, LeanAPAP) plus the 4 OEIS b-files.
- **Inferred, not declared.** The b-file downloads, the extractions and MANIFEST authorship are inferred from context.
- **Related file outside the corpus** (not inventoried): `seats/opus-report.md`, SHA-256 `4011837d…0341`, last write 23:55. It is the FO-prefixed seat report, "Fable/Opus lane (Claude Opus 5.5 via Antigravity)", and it covers rounds 1–2 only.

---

## 2. Claim inventory

**Legend.**

- **Keys** follow the canonical scheme. Inside tables the pipe separator is escaped as `\|`; unescape it when parsing.
- **Their label** is the corpus's own evidence tag:
  - [K] kernel-checked here; [X] exact computation; [N] float64; [P] paper proof here;
  - [L] literature verified from source; [C] external claim; [R] recalled; [D] derived (audit);
  - or their status word.
- **Flags:** looks-right / suspicious / likely-wrong / can't-tell.
- "DB" means the `teorth/erdosproblems` `problems.yaml`, fetched 2026-11-30.

### 2.1 `DOSSIER.md` (round 1)

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C001 | `STATUS\|Erdos142\|open` | #142 is open; the dossier retires 0/1 problems | status | erdosproblems.com/142 | L5; §0 L14 | looks-right — DB: "open" |
| C002 | `META\|order-of-magnitude\|unknown for every k>=3` | Nobody knows the order of magnitude of r_k for any k ≥ 3 | — | literature | §0 L14 | looks-right — no Θ result exists for any k ≥ 3 |
| C003 | `STATUS\|exponent beta_3 existence\|open` | Whether β₃ in r₃ = N·exp(−(log N)^{β₃+o(1)}) exists is unknown | L3 ❌ | — | §0 L14; L68 | looks-right |
| C004 | `META\|beta_3 window\|[1/6,1/2] if it exists` | 1/6 ≤ β₃ ≤ 1/2 | [L] | Raghavan; Behrend | §0 L14; L67 | looks-right |
| C005 | `BOUND\|k>=3\|upper\|OpenAI2026\|N exp(-c_k (log N)^{eps_k})` | OpenAI preprint (23 Sep 2026, 198 pp.) claims a quasipolynomial bound for every fixed k; "exponent not optimized" | [C] | openai/math preprint | §0 L14; L47 | looks-right as a description — matches Thm 1.1 in `sources/quasipoly_AP_paper.txt` L147–158. Unrefereed |
| C006 | `FORMAL\|openai/math Results/Conclusions.lean\|manuscriptQuantitativeDensityTheorem\|proves only N exp(-c (loglog N)^{1+eta})` | The Lean formalisation covers only a much weaker bound | [C] (not rebuilt) | openai/math @3344da59 | §0 L14; L48 | looks-right — Conclusions.lean is in the corpus; the `Model.lean` definition matches our note 14 L97–100 |
| C007 | `STATUS\|Erdos3\|Lean-claimed (not human-reviewed)` | The Lean work "already settles" #3, if the build is sound | [C] | OpenAI Lean | §0 L14; L32 | looks-right — DB: #3 is "open (Lean)", $5000, and the Lean link is "not yet reviewed by a human" |
| C008 | `STATUS\|Erdos140 all-k analogue\|Lean-claimed via OpenAI` | The Lean bound gives r_k ≪ N/(log N)^C for all C and all k | [C] | OpenAI Lean | §0 L14; L65 | looks-right, conditional on the build. Wording: #140 itself is the k = 3 statement |
| C009 | `STATUS\|erdos_142.variants.lower\|settled if OpenAI Lean sound` | `variants.lower` follows from OpenAI's formal bound | [C] | — | §0 L14 | looks-right — later realised as a conditional bridge (R019) |
| C010 | `META\|well-posedness\|"asymptotic formula" undefined` | No definition of an admissible answer exists | [P] | — | §0 L14; §3 L79 | looks-right |
| C011 | `FORMAL\|formal-conjectures 142.lean\|erdos_142\|tautological once answer:=r` | The statement is a tautology once `answer := r k`; "we kernel-checked this" | [K] | `Opus142Vacuity.lean` | §0 L14; §3 L81; F1 L140 | looks-right but trivial. This is upstream's documented convention (`AGENTS.md` L39–41); the lane downgraded it in G68. See §3.7 |
| C012 | `META\|[name] comment 9 Aug 2026\|why expect an asymptotic, not a subsequence?` (the forum user jleng01; inferred name redacted 2026-11-30) | The only comment on the problem page | [L] | erdosproblems.com/142 | §0 L14; §1 L28 | can't-tell — site 403; DB lists 1 forum post, which is consistent |
| C013 | `META\|dossier scope\|five new results, 46-item gap ledger` | Self-description | — | — | §0 L14 | suspicious — the ledger in §10 has 47 rows (G01–G47), and §11 says "G01 … G46" |
| C014 | `META\|#142 statement text` | Quoted statement; page last edited 27 Nov 2026 | [L] | erdosproblems.com/142 | §1 L22 | can't-tell (403); the wording matches the formal-conjectures docstring |
| C015 | `META\|#142 sources\|Er80 p.92; Er81 p.4; Er97c; Va99 1.27` | Bibliographic sources | [L] | erdosproblems | §1 L23 | can't-tell |
| C016 | `META\|#142 prize\|$10000 [Er81]; $1000 [Er97c]; #3 $5000` | Prize values | [L] | erdosproblems | §1 L24 | suspicious (partial) — DB confirms #142 at $10000 and #3 at $5000; the $1000 [Er97c] figure is not confirmed |
| C017 | `META\|Erdos softer asks\|order of magnitude; r_k/r_{k+1}->0 unknown [Er80]` | Erdős quote ("we do not even know whether…") | [L] | Er80, Va99 | §1 L25 | looks-right — the same quote underlies issue #8740 (verified) |
| C018 | `META\|site remark\|asymptotic far out of reach even for k=3` | Site remark; thanks Zach Hunter | [L] | erdosproblems | §1 L26 | can't-tell (403) |
| C019 | `META\|community signals\|"looks difficult" from leading researchers; 11 "working on"; comments suspended` | Social signals on the site | [L] | erdosproblems | §1 L27 | can't-tell (403) |
| C020 | `FORMAL\|formal-conjectures\|ErdosProblems/142.lean @ b33be91` | Location and commit of the formal statement | [L] | local clone | §1 L29 | looks-right — local checkout HEAD is `b33be91`, toolchain v4.33.1 |
| C021 | `VALUE\|OEIS b-file ranges\|A003002 n<=211; A003003 n<=142; A003004 n<=115; A003005 n<=147` | Data extents | [L] | OEIS | §1 L30 | looks-right — OEIS A003002 lists "n = 0..211" (Cariboni), checked live; the local files match |
| C022 | `STATUS\|related problems\|#3 claimed 2026; #139 Szemeredi; #140 Kelley-Meka; #201; #219` | Related problems | — | erdosproblems | §1 L32 | looks-right |
| C023 | `BOUND\|k=3\|upper\|Roth1953\|N/loglog N` | Roth's bound | [L] | Roth 1953 | §2.1 L41 | looks-right |
| C024 | `BOUND\|k=3\|upper\|HeathBrown1987\|N/(log N)^c` | Also Szemerédi 1990 | [L] | — | L41 | looks-right |
| C025 | `BOUND\|k=3\|upper\|Bloom2016\|N (loglog N)^4/log N` | The row folds in Bourgain 1999/2008 and Sanders 2011 | [L] | — | L41 | looks-right — compressed history (Sanders had (loglog N)^6) |
| C026 | `BOUND\|k=3\|upper\|BloomSisask2020\|N/(log N)^{1+c}` | Logarithmic barrier broken | [L] | — | L41 | looks-right |
| C027 | `BOUND\|k=3\|upper\|KelleyMeka2023\|N exp(-c (log N)^{1/12})` | FOCS 2023 | [L] | — | L42 | looks-right |
| C028 | `BOUND\|k=3\|upper\|BloomSisask2023\|N exp(-c (log N)^{1/9})` | arXiv:2309.02353 | [L] | — | L43 | looks-right — it is also Thm 1.3 in Raghavan v3 (local text) |
| C029 | `BOUND\|k=3\|upper\|Raghavan2026\|N exp(-c (log N)^{1/6} (loglog N)^{-1})` | Raghavan v3, 15 May 2026 | [L] (abstract verified) | arXiv:2603.27045v3 | L44 | looks-right — checked live (v3 is current). Thm 1.4 is stronger, with `(loglog N)^{-1/6}`; see D/S rows |
| C030 | `BOUND\|k=4\|upper\|GreenTao2017\|N/(log N)^c` | Mathematika 2017 | [L] | — | L45 | looks-right |
| C031 | `BOUND\|k>=5\|upper\|LengSahSawhney2024\|N exp(-(loglog N)^{c_k})` | arXiv:2402.17995 | [L] | — | L46 | looks-right |
| C032 | `BOUND\|k>=3\|upper\|OpenAI2026Lean\|N exp(-c (loglog N)^{1+eta})` | Not rebuilt; toolchain v4.34.1; `enable_nanoda: false` | [C] | openai/math | L48 | looks-right — the JSON in the corpus shows nanoda off; v4.34.1 per our note 14 |
| C033 | `BOUND\|k=3\|lower\|Behrend1946\|N exp(-2 sqrt(2 log 2) sqrt(log N)(1+o(1)))` | Behrend | [L] | — | §2.2 L53 | looks-right |
| C034 | `BOUND\|k=3\|lower\|Elkin2011\|Behrend x (log N)^{1/4}` | Elkin; Green–Wolf | [L] | — | L54 | looks-right — wording is loose. Elkin gains about √(log N) over Behrend's (log N)^{−1/4} form |
| C035 | `BOUND\|k=3\|lower\|ElsholtzHunterProskeSauermann2024\|first quasipolynomial improvement of Behrend` | Exact constant not re-verified | [L] (abstract) | arXiv:2406.12290 | L55 | looks-right — abstract checked live |
| C036 | `BOUND\|k>=3\|lower\|Rankin1961/OBryant2011\|N 2^{-n 2^{(n-1)/2} (log N)^{1/n} + (1/2n) loglog N}` | n = ⌈log₂ k⌉ | [L] (secondary) | — | L56 | looks-right — O'Bryant's logs are base 2, which is not stated here |
| C037 | `FORMAL\|Mathlib\|roth_lower_bound\|N exp(-4 sqrt(log N)) <= rothNumberNat N` | Also `rothNumberNat_isLittleO_id` | [L] | local Mathlib | L57 | looks-right — found in the pinned Mathlib (`Behrend.lean` L481, `Corner/Roth.lean` L196) |
| C038 | `META\|consequence ladder\|L0..L6 with theta_k = log(N/r_k)` | Rung definitions | framing | — | §2.3 L59–71 | looks-right |
| C039 | `STATUS\|L0 r_k=o(N)\|proved all k` | Szemerédi | ✅ | — | L64 | looks-right |
| C040 | `STATUS\|L1 r_k<<N/(log N)^C all C\|k=3 proved; k>=4 only via OpenAI Lean` | — | ✅/[C] | — | L65 | looks-right — the LSS and Green–Tao bound shapes do not give this |
| C041 | `STATUS\|L1' r_k=o(N/log N)\|k=3 proved; k>=4 only via OpenAI Lean` | That is `variants.lower` | ✅/[C] | — | L66 | looks-right |
| C042 | `STATUS\|L2 quasipolynomial shape\|k=3 both sides; k>=4 upper side via OpenAI paper only` | — | ✅/[C] | — | L67 | looks-right |
| C043 | `STATUS\|L3-L6\|open for every k` | Exponent, log-asymptotic, order of magnitude, asymptotic | ❌ | — | L68–71 | looks-right |
| C044 | `META\|L2->L6 distance k=3\|pin beta, constant, lower-order factors, constant factor; may oscillate` | — | — | — | L73 | looks-right |
| C045 | `META\|tautology\|r~r; an admissible class is needed` | — | [P] | — | §3 L79 | looks-right |
| C046 | `META\|computability trap\|r_k computable so an algorithm is no formula; restrict to Hardy/exp-log/regularly varying class` | — | [P] | — | L80 | looks-right |
| C047 | `FORMAL\|Opus142Vacuity.lean\|tautology theorems\|answer:=r makes erdos_142, isTheta, three one-line refl` | — | [K] | local Lean | L81 | looks-right, but proved only on a local copy (§3.7) |
| C048 | `HYP\|negative resolution\|for every f in a natural class r_k/f fails to converge` | the forum user jleng01's angle (inferred name redacted 2026-11-30) | [P] framing | — | L82 | can't-tell — open |
| C049 | `HYP\|periodic-factor answer\|r_3 ~ N exp(-c sqrt(log N)) (log N)^a P(sqrt(log N))` | Trollope–Delange-type; acceptability is a dilemma | dilemma | — | L83 | can't-tell — speculative |
| C050 | `FORMAL\|Opus142Vacuity.lean\|maxCard_add_le\|r_k(M+N) <= r_k(M)+r_k(N)` | Against the upstream `maxCard` | [K] | local Lean | §4 L92 | looks-right — the proof reads correctly; standard axioms |
| C051 | `FORMAL\|Opus142Vacuity.lean\|maxCard_two_mul_le\|r_k(2M) <= 2 r_k(M)` | — | [K] | — | L92 | looks-right |
| C052 | `META\|dyadic identity\|prod_{j<J} 2r(2^j)/r(2^{j+1}) = 2^J/r(2^J), factors >=1 (k>=2)` | — | [P] | — | L94–97 | looks-right (telescoping, with r(1) = 1) |
| C053 | `COMPUTE\|E4 dyadic identity\|exact for k=3..6 up to 2^7` | — | [X] | lab | L97 | suspicious (minor) — their own output has J = 7 for k = 3, 4, 6 but only J = 6 for k = 5 |
| C054 | `META\|Theorem O1\|#bad doublings <= 2 theta_k(2^J)/eps << J^{1/ceil(log2 k)}/eps; O(sqrt J/eps) k=3` | Sparse-defect count | [P] | O'Bryant | L98 | looks-right |
| C055 | `META\|O1 log-density\|B_eps={N: r(2N)<=(2-eps)r(N)} has log density 0; sum 1/N << eps^{-1}(log X)^{1/n}` | Parity folding via r(M) ≥ √M | [P] | Salem–Spencer | L100–102 | looks-right |
| C056 | `META\|Raghavan forces many defects\|sum_{N<=X} D(N)/N >= c (log X)^{1/6-o(1)}` | — | [P] | Raghavan | L104 | looks-right |
| C057 | `META\|O2 gate\|r_k~f, f regularly varying (index 1) => r_k(lambda N)/r_k(N)->lambda` | — | [P] | — | L107 | looks-right |
| C058 | `HYP\|H1 r_k(2N)/r_k(N)->2\|open; "apparently new as a named target"` | Necessary for every natural answer | OPEN | — | L108 | looks-right that it is open; the novelty claim can't-tell |
| C059 | `META\|refutation route\|liminf r_k(2N)/r_k(N) < 2 refutes all regularly varying formulas` | — | [P] | — | L109 | looks-right |
| C060 | `COMPUTE\|E3 doubling k=3\|mean 1.60 on N in [53,105], min 1.5; exact doubling only at N=1,3,7,8` | — | [X] | lab | L110; §13 L308 | looks-right (`lab_stdout`) |
| C061 | `META\|small-N growth\|data look like N^{0.68}` | — | [X]? | — | L110; §8 L191 | can't-tell — no fit appears in the lab outputs |
| C062 | `META\|Behrend sawtooth in sqrt(log N) compatible with regular variation` | — | [P] | — | L111 | looks-right |
| C063 | `META\|O3\|r_3 = o(r_k) for all k>=65; k>=513 with Bloom-Sisask only` | — | [P from L] | Raghavan; O'Bryant | L114 | looks-right |
| C064 | `META\|O3 unlock table\|beta>1/6 => k>=33; >1/5 => 17; >1/4 => 9; >1/3 => 5` | — | [P] | — | L116–122 | looks-right |
| C065 | `META\|O3 ceiling\|best possible r_3=o(r_5) (needs beta>1/3); beta>1/2 impossible` | — | [P] | Behrend | L122 | looks-right |
| C066 | `META\|shape barrier\|r_3/r_4->0 not reachable by exponent comparison` | Both lower bounds are exp(−C√log N) | [P] | — | L124 | looks-right |
| C067 | `META\|power-of-two transitions\|r_k/r_{k+1}->0 via exponents only at k=2^m (4 vs 5: beta_4>1/3; 8 vs 9: beta_8>1/4)` | — | [P] | — | L124 | looks-right — the notation "k = 2^{n−1}" is ambiguous |
| C068 | `META\|OpenAI eps_k not explicit` | Useless for O3-type comparisons | — | — | L124 | looks-right — paper: "the exponent is not optimized" |
| C069 | `META\|O4 sandwich\|max_M r_k(M)/(M+D) <= delta_k(D) <= r_k((k-1)D+1)/((k-1)D+1)` | Step-bounded density | [P]+[X] | — | L127–129 | looks-right — I re-derived both directions |
| C070 | `META\|O4 constant\|delta_k(D) asymp r_k(D)/D within factor 2k/(k-1)` | — | [P] | — | L129 | looks-right |
| C071 | `META\|step-bounded proxy\|exactly as hard as order of magnitude of r_k` | A faithful proxy, not a shortcut | [P] | — | L129 | looks-right |
| C072 | `COMPUTE\|O5 non-nesting k=3\|[1,14] unique optimum (8) extends to <=9 in [1,28] (r_3(28)=11); [1,20] optimum 9 -> best 12 vs r_3(40)=15` | From the Codex half-extension data | [X] | Codex `half_extension.py` | L132 | looks-right — the m = 14 and m = 20 rows of the rerun JSON agree |
| C073 | `META\|O5 inference\|greedy/inductive constructions cannot be asymptotically optimal` | — | — | — | L132 | suspicious — generalises from m ≤ 20 (k = 3). For k = 4, 5 some optimal halves do extend to the optimum (k = 4 m = 14; k = 5 m = 14) |
| C074 | `FORMAL\|142.lean\|erdos_142.variants.lower\|named "lower" but states upper bound o(N/log N)` | F2 | bug | upstream file | §5 L141 | looks-right — local `142.lean` L49–52 |
| C075 | `FORMAL\|142.lean\|erdos_142\|no k>=3 guard; maxCard 0 = maxCard 1 = N; r_2 = 1` | F3 | issue | upstream | L142 | looks-right — `erdos_142 (k : ℕ)` is unguarded, and the upstream lemmas `maxCard_zero` and `maxCard_one` exist. Harmless for an answer-type statement |
| C076 | `FORMAL\|OpenAI extremalNumber vs upstream maxCard\|differ at k in {0,1} (0 vs N); agree for k>=2` | F4 | conflict | both repos | L143 | looks-right — static reading of both definitions (`HasAP A 0` and `HasAP A 1` hold trivially or for nonempty A) |
| C077 | `FORMAL\|142.lean\|variants.lower\|closable from OpenAI (loglog)^{1+eta} via a bridge` | F5 | gap | — | L144 | looks-right — done conditionally in round 3 |
| C078 | `FORMAL\|OpenAI paper vs Lean\|paper (log N)^{eps_k}; Lean only (loglog N)^{1+eta}` | F6 | concern | — | L145 | looks-right — consistent with OpenAI's own scope note (our note 14) |
| C079 | `FORMAL\|142.lean\|ratio question, L3, L4\|not formalized anywhere` | F7 | gap | — | L146 | looks-right for formal-conjectures; "anywhere" can't-tell |
| C080 | `META\|erdosproblems "Formalised? Yes" for vacuous Lean content` | F8 (= G11) | blindspot | erdosproblems | L147 | suspicious — DB does show formalized "yes", but the statement is the standard answer template, not vacuous. Never retracted after G68 |
| C081 | `FORMAL\|OpenAI comparator config\|enable_nanoda false; v4.34.1; no multi-kernel replay` | F9 | concern | JSON | L148 | looks-right |
| C082 | `FORMAL\|142.lean\|TODO(firsching)\|known small-k upper bounds not added` | F10 | gap | upstream | L149 | looks-right — `142.lean` L68 |
| C083 | `CONSTRUCT\|Salem-Spencer base-3 digits {0,1}\|count/N^{log3 2} = 1 at 3^j; = 2^{1-log3 2} ~ 1.2915 at 2*3^j` | Exact digit DP to 3^30 | [X] | lab E6 | §6 L155 | looks-right — the counts are 2^j and 2^{j+1}; the true limsup is 2^{log₃2} ≈ 1.5486 (grid value 1.542) |
| C084 | `META\|no C N^{log3 2} asymptotic for that set (log-periodic factor)` | — | [X] | — | L155 | looks-right |
| C085 | `COMPUTE\|E8 optimized Behrend\|normalised ratio in [2.45,10.97]; 22 local maxima; N<=10^10; 383 (d,m) pairs` | Parameter switching gives a sawtooth in √log N | [N] | lab | L156; §13 L313 | looks-right — float64 FFT counts; numerical only |
| C086 | `HYP\|Behrend-like extremizers at every scale => r_k/f oscillates for every smooth f` | Implication | — | — | L157 | can't-tell |
| C087 | `META\|subadditivity forbids only oscillation fast in log N` | — | [P] | — | L157 | can't-tell (imprecise) |
| C088 | `META\|pre-asymptotic horizon\|N ~ e^{1000} to separate (log N)^{1/2} from (log N)^{1/6} by factor 10` | — | [N] | — | L158 | looks-right — the arithmetic gives (log N)^{1/3} = 10 |
| C089 | `META\|exact computation can never settle #142` | The frontier is N = 211 | — | — | L158 | looks-right |
| C090 | `BOUND\|k=3 F_3^n\|upper\|EllenbergGijswijt2017\|2.756^n` | Cap sets | [R] | — | §7 L166 | looks-right |
| C091 | `BOUND\|k=3 F_p^n\|lower\|ElsholtzHunterProskeSauermann2024\|(cp)^n, c>1/2` | — | [L] | arXiv:2406.12290 | L166 | looks-right — abstract checked live |
| C092 | `CONSTRUCT\|FunSearch cap-set constructions (Nature 2024)\|AI-found` | — | [R] | — | L166 | looks-right |
| C093 | `META\|finite-field model lacks an asymptotic; power saving impossible over Z (Behrend)` | — | — | — | L166 | looks-right |
| C094 | `META\|Z_N <-> [N] transfers lose constants; useless for ~` | — | — | — | L167 | looks-right |
| C095 | `META\|ergodic/compactness methods structurally blind to L4-L6` | — | — | — | L168 | looks-right |
| C096 | `META\|higher-order Fourier and OpenAI cells are upper-bound engines only` | — | — | — | L169 | looks-right |
| C097 | `META\|Cameron-Erdos counting 2^{O(r_k(n))} for infinitely many n (BLS IMRN 2017)` | — | [L] | BLS | L170 | looks-right |
| C098 | `HYP\|BLS "infinitely many n" reflects irregularity of r_k` | Their reading (G44) | — | — | L170 | looks-right — confirmed in round 2 (BLS Lemma 3.2) |
| C099 | `META\|discrete-scale-invariance analogy\|log-periodic corrections` | — | — | — | L171 | can't-tell (analogy) |
| C100 | `META\|Behrend as lattice points on spheres; 2 sqrt(2 log 2) an entropy optimum` | — | — | — | L172 | can't-tell |
| C101 | `META\|#201\|KSS R_k asymp G_k; is R_3/G_3 -> 1?` | — | — | — | L173 | looks-right (plausible) |
| C102 | `META\|OpenAI companion vdW paper (W(k) vs r_k)` | — | [C] | — | L174 | can't-tell |
| C103 | `VALUE\|r_3 exact up to N=211\|Cariboni` | — | [L] | OEIS | L175 | looks-right — OEIS |
| C104 | `COMPUTE\|Ergezer2026 arXiv:2606.04016\|witness-split refinement` | — | [L] (OEIS citation) | OEIS | L175 | looks-right — it exists (31 May 2026, cs.LO) and works on whether r₃(212) is 43 or 44 |
| C105 | `META\|logic portal\|"formula" as definability; negative #142: r_k not ~ any exp-log function` | — | — | — | L176 | looks-right (framing) |
| C106 | `META\|AI ecosystem\|~hundreds of OpenAI 2026 "solutions" (Hadwiger counterexample, VP != VNP, ...)` | — | [C] | — | L177 | can't-tell — the scale fits (hundreds of manuscripts per our note 14); the two named results are unverified and extraordinary |
| C107 | `HYP\|r_3/r_4 may not -> 0 (equal extremal constants)` | "Opposite" angle | — | — | §8 L186 | can't-tell |
| C108 | `COMPUTE\|E7 r_3/r_4\|0.75 -> 0.57 for N<=142 (inconclusive)` | — | [X] | lab | L186; §13 L312 | looks-right |
| C109 | `META\|distorted variants\|only translation/reflection harmless for ~` | — | — | — | L187 | can't-tell |
| C110 | `META\|prize inversion\|$1000 (#142) vs $5000 (#3): prizes not monotone in difficulty` | — | — | — | L188 | suspicious — DB lists $10000 for #142, which exceeds #3's $5000. The inversion rests on the unconfirmed [Er97c] figure |
| C111 | `META\|uncanny valley\|N^{0.68}-like data, doubling 1.6; curve fits meaningless` | — | — | — | L191 | looks-right (in spirit) |
| C112 | `META\|AI swarm\|11 working-on users, suspended comments, mass AI preprints` | — | — | — | L193 | can't-tell |
| C113 | `META\|self-assessment\|dossier is pre-asymptotic; maps but cannot cross L2->L6` | — | — | — | L194 | looks-right |
| C114 | `FORMAL\|H0' sparse defect\|Lean next` | Reduction node | [P] | — | §9 L205 | looks-right — done in round 2 (D015) |
| C115 | `META\|H3 r_3=o(r_65)\|true from literature; Lean would need Raghavan+O'Bryant (heavy)` | — | [P from L] | — | L208 | looks-right |
| C116 | `GAP\|H5 negative #142\|needs a definition of the admissible class first` | — | OPEN | — | L210 | looks-right |
| C117 | `META\|reduction protocol\|glue H1->...->Target meaningless; nodes REDUCTION_ONLY` | — | — | — | L200, L212 | looks-right |
| C118 | `META\|self-correction G36\|2^{1-alpha} misprinted 1.2920, corrected to 1.2915` | error | — | — | §10 L255 | looks-right — the value is 1.29152 |
| C119 | `META\|self-correction G47\|O3 unlock table off by one column, fixed` | error | — | — | L266 | looks-right — the current table checks out |
| C120 | `META\|claim IDs\|OPUS142-O1..O5, F1..F10, G01..G46` | Protocol | — | — | §11 L272 | suspicious (minor) — the ledger reaches G47, and the seats file uses FO ids |
| C121 | `META\|dedup rule\|equal statements after normalising; keep strongest label K>X>P>L>C>R` | Protocol | — | — | L273 | looks-right |
| C122 | `META\|red flags for other agents\|check vacuity before "solved #142"; OEIS curve fits; paper bound cited as Lean-verified; Z_N transfers` | Protocol | — | — | L274 | looks-right |
| C123 | `META\|lane split proposal\|Astra novelty/PDF checks; Fable bridge; Neon finite field + #201; OpenCode delta_k(D)` | Protocol | — | — | L275 | n/a — process |
| C124 | `FORMAL\|Opus142Vacuity.lean\|#print axioms\|[propext, Classical.choice, Quot.sound]; exit 0; zero warnings` | Build result | [K] | `lean_output.txt` | §12 L285–292 | looks-right — the log has no command or toolchain line |
| C125 | `FORMAL\|Opus142Vacuity.lean\|no sorry/admit/native_decide/axiom in proof code` | — | — | — | L293 | looks-right — static reading ("sorry" appears only inside a comment) |
| C126 | `FORMAL\|TamperMustFail.lean\|N~2N via IsEquivalent.refl rejected (type mismatch, exit 1)` | Negative control | — | `tamper_output.txt` | L294 | looks-right — a weak control: it only shows that `refl` does not unify |
| C127 | `FORMAL\|Opus142 Lean stack\|single kernel; Mathlib-based v4.33.1, not the six-kernel zero-Mathlib v4.35.0 standard` | Disclosed deviation | — | — | L295–298 | looks-right |
| C128 | `COMPUTE\|E1 independent exact solver\|0 mismatches vs OEIS (r3<=58, r4<=40, r5<=34, r6<=30)` | — | [X] | lab | §13 L306 | looks-right (`lab_stdout` L2) |
| C129 | `COMPUTE\|E2 subadditivity + 1-Lipschitz\|0 violations on all OEIS data` | — | [X] | lab | L307 | looks-right |
| C130 | `COMPUTE\|E4\|k=3 product 4 = 128/32; k=4 128/53` | — | [X] | lab | L309 | looks-right — r₄(128) = 53 in the b-file |
| C131 | `COMPUTE\|E5 eps-bad log density\|large in data range (k=3: 0.29, 0.65, 0.69 at eps=1/2, 1/4, 1/10)` | Pre-asymptotic | [X] | lab | L310 | looks-right |
| C132 | `COMPUTE\|E6 exact witnesses\|count(3^30)=2^30; count(2*3^30)=2^31` | — | [X] | lab | L311 | looks-right |
| C133 | `COMPUTE\|E7 adjacent ratios\|r4/r5 ~0.69-0.79; r5/r6 ~0.87-0.95` | — | [X] | lab | L312 | suspicious (minor) — their own output gives min r₄/r₅ = 0.656 and min r₅/r₆ = 0.80; the quoted ranges are 20-step samples |
| C134 | `COMPUTE\|E9 theta_3/sqrt(ln N)\|0.42 -> 0.69 for N<=211; cannot discriminate exponents` | — | [N] | lab | L314 | looks-right |
| C135 | `COMPUTE\|E10 O4 sandwich\|holds on all 24 Codex certificates` | — | [X] | lab + Codex | L315 | looks-right — all 24 rows hold; the current Codex file is identical (24 rows) |
| C136 | `COMPUTE\|Codex audit\|finite_range.py verify passes; half_extension.py re-run byte-identical` | — | [X] | Codex scripts | L316 | looks-right — the hash equality was verified |
| C137 | `META\|epistemic tally\|(A) none; (B) O1, O3, O4 new but maybe folklore; (D) statement-level F1, F2` | — | — | — | §14 L322–328 | looks-right (F1 was later downgraded) |
| C138 | `META\|AI disclosure\|all drafted by Claude Opus 5.5 via Antigravity under the user's direction; no fabricated DOIs/reviews` | Disclosure | — | — | L329 | looks-right — my checks found no fabricated citation |
| C139 | `META\|sources consulted\|openai/math @3344da59; formal-conjectures b33be91; arXiv 2603.27045, 2406.12290, 2402.17995; OEIS` | — | — | — | §15 L332–336 | looks-right |

### 2.2 `DOSSIER_ROUND2.md`

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| D001 | `META\|dedup O3\|subsumed by atlas FRONTIER (exists j in [3,64], liminf r_j/r_{j+1}=0)` | — | subsumed | ATLAS/FRONTIER | §0 L14 | can't-tell (outside the corpus); consistent with O6 |
| D002 | `META\|dedup O4\|subsumed by atlas D06 with sharper constant 1+D/L_D` | — | subsumed | ATLAS | L15 | can't-tell |
| D003 | `META\|G39 closed\|EHPS constant 2 sqrt(log2(24/7))` | Base-2 form | closed | FRONTIER | L17 | looks-right — ≈ 2.667 against Behrend's 2√2 ≈ 2.828 |
| D004 | `META\|G40 closed\|O'Bryant via FRONTIER primary link` | — | closed | FRONTIER | L18 | can't-tell |
| D005 | `META\|G44 closed\|MOR (Jul 2026) give 2^{Theta(r_k)} counting for all N` | — | closed | MOR | L19 | looks-right — MOR Thm 1.4 (abstract checked live) |
| D006 | `META\|O1 credit\|same engine as Pollard-Codex (windowed); additions: uniform-lambda O1', kernel-checked N form` | Credit reassignment | — | SOURCE_AUDIT §3.4 | L20; §9.1 L113 | looks-right |
| D007 | `META\|Theorem O1'\|monotone, 1-Lipschitz, subadditive s=N^{1-o(1)} => uniform regular variation on compacts off a log-null set` | For every r_k with k ≥ 3, and f_{k,D} | [P] | O'Bryant | §1 L27–38 | looks-right — steps 1–6 check out (it is trivial for f_{k,D}, which is linear) |
| D008 | `META\|O1' meaning\|H1 true except on a log-negligible set; remaining content = exceptional set` | — | — | — | L40 | looks-right |
| D009 | `META\|O1' novelty\|two searches found no statement; method classical; likely folklore` | Novelty | partial G38 | web | L42 | looks-right (properly hedged) |
| D010 | `META\|Theorem N02\|natural-density upgrade impossible from elementary properties (ramp countermodel)` | — | [P]+[N] | atlas N01 | §2 L46–52 | looks-right — U is provably monotone, 1-Lipschitz and subadditive (h(n)/n is nonincreasing and Φ′ ≤ 0.65 < 1). Caveat: the "elementary class" omits the round-3 product inequality |
| D011 | `COMPUTE\|N02 prediction\|bad-set upper natural density >= 0.648 at X=1.964 e^{2^i}; log density ~1.04 i/2^i -> 0` | — | [P] | — | L48 | looks-right — I recomputed the window [0.692, 1.964] |
| D012 | `COMPUTE\|round2_lab R1\|monotone, increments <=1 to 4e6; subadditive on all pairs <=2500 and 2e6 random pairs` | — | [N] | lab | L50 | looks-right (`round2_results.json`) |
| D013 | `COMPUTE\|round2_lab R2\|natural density 0.688 (t=8), 0.665 (t=16); log density 0.43 -> 0.30` | — | [N] | lab | L50 | looks-right |
| D014 | `META\|log density is the hard ceiling of telescoping (elementary class)` | — | — | — | L52; §6 L74 | looks-right for that class |
| D015 | `FORMAL\|Opus142Vacuity.lean\|sparse_defect\|b^bad r_k(2^J) <= a^bad 2^J; bad=#{j<J: b r(2^{j+1}) <= 2a r(2^j)}` | ℕ form | [K] | local Lean | §3 L56–58 | looks-right — the induction reads correctly; standard axioms |
| D016 | `META\|sparse_defect corollary\|bad <= C J^{1/n}/log(b/a) from Rankin/O'Bryant` | — | — | — | L58 | looks-right |
| D017 | `META\|Theorem O6\|some fixed j in [3,64] has r_j/r_{j+1} -> 0 on a set of upper density >= 1/62` | — | [P from L] | Raghavan; O'Bryant | §4 L62–64 | looks-right — pigeonhole over 62 indices |
| D018 | `META\|O6 log-density variant\|same with upper log density (j may differ)` | — | — | — | L64 | looks-right |
| D019 | `HYP\|O6 conditional all-k\|if OpenAI Thm 1.1 holds, each k has j in [k,K(k)) with r_j/r_{j+1}->0 on upper density >=1/(K(k)-k)` | — | [C] | OpenAI | L66 | looks-right (conditional) |
| D020 | `FORMAL\|Opus142Variants.lean\|7 Prop targets (RatioQuestion..RegularVariation), no sorry` | Non-vacuous library | [K-typechecked] | local Lean | §5 L70 | looks-right — the definitions read correctly |
| D021 | `FORMAL\|Opus142Variants.lean\|ParametricAsymptotic -> exists f; -> OrderOfMagnitudeBehrendType` | Sanity theorems | [K] | — | L70 | looks-right (trivial) |
| D022 | `META\|variants library as candidate upstream fix for F1/F7\|not yet filed` | — | — | — | L70 | looks-right — the later #8740 covers only the ratio variant and the rename |
| D023 | `META\|convergent re-derivation\|three lanes reached log-density-zero exceptional sets` | — | — | other lanes | §6 L74 | can't-tell |
| D024 | `HYP\|ceiling breakers\|structure theorems; AP-specific superadditivity r(2N)>=2r(N)-o(r(N)); approximant with f(n_{j+1})/f(n_j)->1` | — | — | FRONTIER | L75 | looks-right as open directions |
| D025 | `META\|self-check\|G39/G40 closed by other lanes; O3/O4 found elsewhere; lane overlap larger than predicted` | — | — | — | L76 | n/a — process |
| D026 | `META\|lane map\|Codex certificates/half-extension; MiniMax/OpenCode cyclic caps alpha_{k,D}; Neon 4 lattice gas; GLM synthesis; Opus formal audit` | — | — | — | L77 | n/a — process |
| D027 | `META\|FO06 is the first kernel-checked instance (that we know of)` | Priority | — | — | §9.1 L113 | can't-tell |
| D028 | `META\|O1' vs Pollard window\|O1' handles bounded lambda; Pollard needs (log n)^{20k}, costing a loglog factor` | — | — | — | L114 | looks-right |
| D029 | `HYP\|reverse portal\|#142 at L4 (N exp(-(c+o(1))(log N)^beta), beta<1) => all-n Cameron-Erdos counting, via Pollard-Codex` | — | [D] | Pollard–Codex [C] | L115 | looks-right (conditional on Pollard–Codex) |
| D030 | `META\|Kiral if correct\|upper deficit Theta-shaped; window [1/6,1/2] unchanged` | — | — | — | L116 | looks-right |

### 2.3 `round2/SOURCE_AUDIT.md` (delegated subagent)

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| S001 | `META\|Kiral PDF integrity\|MD5 matches Zenodo checksum` | — | [L] | Zenodo API | L29 | looks-right — I recomputed it: match |
| S002 | `META\|Kiral metadata\|UAEU affiliation; 2026-11-29; CC-BY-4.0; preprint; 16 pp.; single file` | — | [L] | Zenodo | §1.1 L36–39 | looks-right — the live record agrees |
| S003 | `META\|Kiral AI note\|AI-generated and AI-reviewed; Claude Code made the argument; ChatGPT/Codex assisted; compiler did not verify` | — | [L] | PDF front matter | L40–41 | looks-right — local text L4–6. The Zenodo page itself carries no AI statement |
| S004 | `BOUND\|k=3\|upper\|Kiral2026\|C N exp(-c (log N)^{1/6})` | Theorem 1.2 | unverified | Zenodo 10.5281/zenodo.24643030 | §1.2 L44–47 | can't-tell — AI-generated, with no human check |
| S005 | `META\|Kiral improvement\|removes Raghavan's (loglog N)^{-1/6}; rank O(L^5/log L); log(1/density) O(L^6)` | Comparison table | [L] | PDF §7 | §1.3 L50–60 | looks-right (as a description) |
| S006 | `META\|Kiral new step\|spectral L2-mass split: local Chang at threshold ~K^{-1/2} on sifted set, or L2 increment; O(L/log L) large steps` | — | [L] | PDF Prop 5.1 | §1.4 L63–67 | looks-right (as a description) |
| S007 | `META\|audit line-by-line\|no error in Lemma 3.2, Prop 5.1 Step 4, §6 constants` | — | [D] | — | §1.5 L70–89 | can't-tell — a single AI reader |
| S008 | `META\|Remark 4.6\|counterexample to Raghavan Thm 4.9 as printed is correct` | — | [D] | Raghavan v3 | L90–93 | looks-right — re-checked against local v3 p. 19 |
| S009 | `META\|Lemma 4.4 diagnosis\|u*u should be u∘u (Lemma 4.3 needs f-hat >= 0)` | Typo-level | [D] | Raghavan p. 12 | L94 | looks-right — local v3 text L422 confirms |
| S010 | `META\|Kiral references exist\|Croot-Sisask GAFA 2010; Kelley-Meka FOCS 2023; Schoen-Sisask FMS 2016; BS 2309.02353` | — | [L] (Crossref) | — | L95–100 | looks-right |
| S011 | `GAP\|Kiral black boxes\|Raghavan Lemma 4.5; BS Lemma 7; A.7, A.8, A.3, A.4; Schoen-Sisask Thm 5.1 unaudited` | K-u1..u6 | [C] | — | §1.6 L103–110 | looks-right (as a gap) |
| S012 | `META\|Kiral Remark 4.7\|cites a "repository" PDF not attached to the Zenodo record` | R2-K03 | verified | Zenodo JSON | L107; L133 | looks-right — the record has one file |
| S013 | `STATUS\|Kiral2026 Thm 1.2\|unverified (not likely-flawed)` | Verdict | unverified | — | §1.8 L121–126 | can't-tell |
| S014 | `META\|Raghavan history\|v1 27 Mar, v2 1 May, v3 15 May 2026; 24 pp.` | — | [L] | arXiv | §2.1 L141–143 | looks-right — checked live |
| S015 | `META\|Raghavan abstract vs Thm 1.4\|abstract (loglog)^{-1}, theorem (loglog)^{-1/6}; compatible` | R2-R01 | [L] | v3 | §2.2–2.3 L146–151 | looks-right — both texts are in the corpus |
| S016 | `META\|downstream citation\|MOR cite the weaker abstract form` | R2-P07 | [L] | MOR p. 3 | L152; L236 | looks-right |
| S017 | `META\|Raghavan iteration\|N <= exp(O(L^6 log L)) => L >= c (log N/loglog N)^{1/6}` | — | [L]+[D] | v3 p. 11 | L153–155 | looks-right |
| S018 | `GAP\|Raghavan explicit constant\|no exponent constant; only Bohr constant c=1/(2^13*100)` | R2-R05 | [L] | v3 p. 10 | L156 | looks-right |
| S019 | `BOUND\|k=3 F_q^n\|upper\|Raghavan2026\|exp(-Omega((log N)^{1/5})) N` | Finite-field companion (not new) | [L] | v3 Thm 1.5 | L157 | looks-right — local text |
| S020 | `META\|Raghavan Thm 4.9 false as printed\|X subset S with mu_X^{(k)}; fix: T subset S, periods in kT-kT` | R2-R02 | [D] | v3 p. 19 | §2.4 L160 | looks-right — I verified the counterexample myself |
| S021 | `META\|Raghavan O(L(sigma)) ill-typed for sigma>1 (L(x)=log(2/x) on (0,1])` | R2-R04 | verified | v3 | L162 | looks-right — definition at v3 p. 3 |
| S022 | `META\|Raghavan minor inconsistencies\|d0 = 0 vs d0 = 1; mismatched parenthesis` | — | [D] | v3 p. 10 | L163 | can't-tell |
| S023 | `META\|Pollard-Codex metadata\|Diderot, 27 Nov 2026, CC BY 4.0, no certificates; "Jordan Pollard · OpenAI Codex"` | — | [L] | Diderot | §3.1 L179–180 | looks-right (local capture) |
| S024 | `META\|Pollard-Codex author mismatch\|.tex says "OpenAI Codex with collaborating AI agents"` | R2-P06 | verified | .tex L11 | L181; L235 | can't-tell (local capture only) |
| S025 | `STATUS\|Pollard-Codex Thm 1\|log2 I_k(n)=(1+o(1)) r_k(n) on a log-density-one set, all k>=3` | Mean excess ≪ loglog X/(log X)^{1−α} | unverified | Diderot | §3.2–3.3 L184–191 | can't-tell — the statement is verified in the local text; the proof is AI-made and unreviewed |
| S026 | `META\|Pollard-Codex engine\|dyadic telescoping of f(s)=log(2^s/r(2^s)) over ~40k log2 T windows; uses only Behrend-Rankin lower bound` | — | [L]+[D] | .tex §4 | §3.4 L194–201 | looks-right |
| S027 | `META\|Pollard-Codex sufficient condition\|rho(n/(log n)^{20k})/rho(n)->1 gives sharp counting at all lengths` | — | [L] | .tex | L211 | looks-right |
| S028 | `META\|Pollard-Codex carries no information on the size of r_k` | R2-P05 | derived | — | L210; L234 | looks-right |
| S029 | `GAP\|Pollard-Codex unchecked inputs\|Campos-Samotij Thm A cheap-cover form; MOR Thm 5.4 first stage` | R2-P02 | unverified | — | §3.6 L223–225 | looks-right (as a gap) |
| S030 | `META\|MOR metadata\|v1 20 Jul 2026; 30 pp.; running-head mismatch` | — | [L] | arXiv | §3.5 L214 | looks-right — checked live (v1 only, 30 pages) |
| S031 | `META\|MOR Thm 1.3\|k>=5: #AP-free subsets = 2^{r_k(n)(1+o(1))} for infinitely many n` | — | [L] | MOR | L216 | looks-right |
| S032 | `META\|MOR Thm 1.4\|k>=3: at most 2^{O(r_k(n))} for all n` | — | [L] | MOR | L217 | looks-right — live abstract |
| S033 | `META\|MOR Thm 2.6; Question 7.1 (k=3,4? all n?); k=3 obstacle at r_3 = n exp(-sqrt(log n))` | — | [L] | MOR pp. 20–21 | L218–220 | looks-right (local text) |
| S034 | `HYP\|Pollard escapes MOR's obstacle by needing only alpha<1` | R2-P03 | derived | — | L232 | can't-tell |
| S035 | `META\|BLS metadata\|v1 10 May 2016; to appear in IMRN` | — | [L] | arXiv | §4.1 L243–244 | looks-right |
| S036 | `META\|BLS restriction source\|Lemma 3.2 smoothness C r(n)/n >= r(M(n))/M(n), M(n)=n log^{3k} n (r/n)^{k+2}, along a sequence` | R2-B01 | verified | BLS pp. 11–13 | §4.2 L247–257 | looks-right |
| S037 | `META\|BLS Thm 1.4 (all n, weaker bound); Cor 1.3 (upper-density statement)` | — | [L] | BLS | L254–255 | looks-right |
| S038 | `META\|MOR removed BLS restriction for 2^{O(r_k)}; sharp count still sequence-only (k>=5)` | R2-B02 | paper-only | MOR | §4.3 L260–263 | looks-right |
| S039 | `FORMAL\|LeanAPAP @b401f6e\|integer theorem int is sorry; targets exponent 1/12` | — | [L] | `APAP/Integer.lean` | §5.1 L279–285 | can't-tell — I did not open the tarball; plausible |
| S040 | `FORMAL\|LeanAPAP README vs Lean\|README promises 1/9; Lean targets 1/12` | R2-L02 | verified | README | L285; L305 | suspicious (one-sided) — the README itself says 1/12 in its "source" paragraph and 1/9 under "Content of this project" |
| S041 | `FORMAL\|LeanAPAP ff\|finrank <= 2^148 L(dens A)^9; imports DummyPositivity (14 sorry); axiom status unknown` | R2-L03 | unverified | `FiniteField.lean` | L286–291 | can't-tell |
| S042 | `FORMAL\|LeanAPAP sorry count\|16 (DummyPositivity 14, Bohr/Regular 1, Integer 1)` | — | [D] | tarball | L292 | can't-tell |
| S043 | `META\|LeanAPAP repo metadata\|redirect to apap; created 2023-03-15; last push 2026-11-23; HEAD b401f6e; v4.37.0-rc1` | — | [L] | GitHub API | L276–277 | can't-tell |
| S044 | `FORMAL\|Mathlib master 8808f888\|AP/Three only Behrend.lean, Defs.lean; qualitative Roth via corners (tower-type); Behrend lower bound` | R2-L01 | [L] | Mathlib | §5.2 L295–298 | looks-right — the formal-conjectures-pinned Mathlib has the same layout |
| S045 | `META\|LeanAPAP partly upstreamed (web summary)` | — | [C] | web | L299 | can't-tell |
| S046 | `GAP\|no kernel-checked quasipolynomial r_3 bound anywhere (LeanAPAP int sorry; Mathlib)` | R2-L01 | verified | — | L304 | looks-right for the places checked |

### 2.4 `DOSSIER_ROUND3.md` (current version)

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| R001 | `META\|history purge\|filter-repo: 25 paths from 10 commits; tip tree identical; force-with-lease push dbc8d68->49e0161; shared working copy soft-reset` | Action log | done | — | §0 L9 | looks-right — the reflog shows `dbc8d68`, then "reset: moving to origin/main" at `49e0161`; the support request lists 25 paths. The old commits still exist in the local object store through the reflog |
| R002 | `META\|licences\|Raghavan & BLS PDFs arXiv non-exclusive (not redistributable); others CC-BY/CC-BY-SA/Apache` | — | — | — | L9 | can't-tell — plausible (the Kıral record is CC-BY-4.0) |
| R003 | `META\|erratum e-mailed to the Raghavan v3 author\|Thm 4.9 counterexample; Lemma 4.4 typo; O(L(sigma)); abstract vs Thm 1.4` | Action log, "AI assistance disclosed" | sent | v3 pp. 12, 18, 19 | L10 | can't-tell that it was sent. Points 1–3 are correct against the local v3 text; point 4 is not an error (the abstract states a weaker, implied bound) |
| R004 | `META\|formal-conjectures #8740 filed\|ratio variant; rename variants.lower; bridge status; #8176 item 1 stale` | Action log | filed | GitHub | L11 | looks-right — checked live: open, AI assistance disclosed, no maintainer reply yet |
| R005 | `CONSTRUCT\|product (digit) lemma\|r_k((2M-1)N) >= r_k(M) r_k(N), k>=3` | Classical | [P] | Behrend/Salem–Spencer | §1 L16–17 | looks-right |
| R006 | `META\|Theorem P1\|r_k(floor((lambda+1)/2)) <= r_k(floor(lambda N))/r_k(N) <= ceil(lambda), lambda>=3; both Matuszewska indices 1 uniformly` | — | [P] | O'Bryant | L19–22 | looks-right |
| R007 | `COMPUTE\|round3_lab T1-T3\|no violations (k=3..6); 28 tight k=3 cases; r_3(3N)=2 r_3(N) occurs` | — | [X] | lab | L24 | looks-right (`round3_results.json`) |
| R008 | `CONSTRUCT\|gapped superadditivity\|r_k(N+M+max(N,M)-1) >= r_k(N)+r_k(M), k>=3` | — | [P] | — | §2 L28 | looks-right |
| R009 | `META\|P2 cap\|f((2+t)x) >= f(x)+f(tx) certifies at most x^{alpha_t}, (2+t)^{alpha_t}=1+t^{alpha_t}; max alpha_1=log3 2; alpha_{1/2}~0.562` | — | [P] | — | L30 | looks-right — minor: α_{1/2} ≈ 0.5639, and "forces at most" should read "certifies no more than" |
| R010 | `META\|fixed-lambda bound\|best pointwise r(2N) >= r(N)` | "Trivial" | [P] | — | L30 | looks-right (the gapped form gives r(2N) ≥ r(N) + 1) |
| R011 | `META\|precise location of H1\|failure only via bounded-factor oscillation at fixed lambda on log-sparse scales, factor <= lambda/r((lambda+1)/2)` | Synthesis of O1′, N02, P1 | [P] | — | L32 | looks-right as a synthesis; relies on N02, whose class omits the product lemma |
| R012 | `HYP\|H1 needs AP-specific fixed-ratio superadditivity r(lambda N) >= (lambda-o(1)) r(N)` | — | — | — | L32 | looks-right (equivalent reformulation) |
| R013 | `HYP\|dimension-budget map\|1/beta = 12 (KM), 9 (BS), 6+log (Raghavan), 6 (Kiral), 2 (Behrend)` | — | speculation | — | §3 L36–44 | can't-tell — the KM/BS splits are "[R-derived]". The Raghavan row (rank L⁵ log L, radius ~L) differs from the audit's split (final rank O(L⁵), log 1/radius O(L log L)) |
| R014 | `HYP\|"Behrend is sharp" as an accounting identity (1/beta >= 2)` | G66 | speculation | — | L46 | can't-tell |
| R015 | `HYP\|iterating Kiral's spectral split is the cheapest next k=3 experiment` | G67 | — | — | L46 | can't-tell |
| R016 | `META\|upstream issues\|#379, #4922, #5628, #7590 closed; #8176 open with item 1 stale at b33be91` | Dedup | — | GitHub | §4 L50 | looks-right for #8176 (open, item 1 = missing k; checked live) and its staleness (the local `142.lean` has `answer (k : ℕ)`). The other issues were not checked |
| R017 | `META\|upstream policy\|AGENTS.md "A tautological value is not a mathematical solution" => F1 a documented convention` | G68 | — | AGENTS.md | L50 | looks-right — local `AGENTS.md` L39–41 |
| R018 | `META\|OpenAI formal code implies variants.lower for all k>=3 (Bloom's reading on #3)` | — | — | erdosproblems #3 | L53 | looks-right |
| R019 | `FORMAL\|Opus142Bridge.lean\|bridge_variants_lower\|QuantitativeDensityTheorem -> variants.lower for all k>1` | — | [K] (conditional) | local Lean | §5 L57–58 | looks-right — static reading; the conclusion matches the upstream statement on a verbatim copy (§3.8) |
| R020 | `FORMAL\|Opus142Bridge.lean\|maxCard_le_extremalNumber\|k>=2` | Definitional bridge | [K] | — | L60 | looks-right |
| R021 | `FORMAL\|Opus142Bridge.lean\|maxCard_two_le_one` | k = 2 case | [K] | — | L61 | looks-right |
| R022 | `FORMAL\|Opus142Bridge.lean\|openai_bound_isLittleO\|C N exp(-c (loglog N)^{1+eta}) = o(N/log N)` | — | [K] | — | L62 | looks-right — the ratio is exp(loglog N − c (loglog N)^{1+η}) → 0 |
| R023 | `FORMAL\|Opus142Bridge.lean\|not_maxCard_one_isLittleO\|statement false at k=1` | Adversarial | [K] | — | L63 | looks-right |
| R024 | `FORMAL\|Opus142Bridge.lean\|axioms standard; exit 0; zero warnings; rebuilt by the lane` | — | [K] | `bridge_output.txt` | L65 | looks-right — the log records command, date and SHA |
| R025 | `GAP\|unconditional variants.lower\|needs trusted build of openai/math manuscriptQuantitativeDensityTheorem` | G71 | gap | — | L67 | looks-right — and the toolchain mismatch (v4.33.1 vs v4.34.1) also blocks linking without a port (my observation) |
| R026 | `META\|rung complexity table\|explicit bound Pi_1; KM-form Sigma_2; variants.lower Pi_3; L5 Sigma_2; L6 Pi_3; ParametricAsymptotic Sigma_4; L3 Sigma_4` | — | [P] | — | §5b L73–81 | suspicious (minor) — L3 (a limit of a computable sequence exists) is Π₃ by the Cauchy criterion; Σ₄ is only an upper bound |
| R027 | `META\|no computation can refute a candidate asymptotic formula (Pi_3)` | — | [P] | — | L84 | looks-right |
| R028 | `META\|independence\|Pi_3/Sigma_4 sentences may be ZFC-independent "unlike the Pi_1 explicit-constant bounds"` | — | [P] | — | L85 | likely-wrong — Π₁ sentences can be independent of ZFC; only *false* Π₁ sentences are refutable |
| R029 | `META\|uncanny inversion\|only explicit-constant bounds are empirically refutable; AI claims (Kiral, OpenAI, Pollard-Codex) partly sanity-testable` | — | [P] | — | L86 | suspicious — those claims have existential constants (Σ₂) or are density statements, which the lane's own table marks as not finitely refutable |
| R030 | `META\|G75 shared-machine contention\|parallel Mathlib-scale builds exhausted the commit limit; LeanAPAP OOM; builds now sequential LEAN_NUM_THREADS=6` | — | concern | — | §6 L103 | can't-tell (operational report) |
| R031 | `META\|G76 openai/math on Windows\|lakefile patches fail under core.autocrlf=true; fix: repo-local autocrlf=false` | — | issue | — | L104 | looks-right (plausible mechanism) |
| R032 | `STATUS\|trusted build openai/math @3344da59\|in progress (TRUSTED_BUILD_PLACEHOLDER)` | — | pending | — | §7 L107 | can't-tell — pending |
| R033 | `STATUS\|trusted build LeanAPAP @b401f6e ff\|first attempt OOM; re-queued (APAP_PLACEHOLDER)` | — | pending | — | L108 | can't-tell — pending |
| R034 | `META\|openai/math size\|sparse lean/ 115k files; Progressions closure 4,774 files; ~25 patched dependencies` | — | — | — | L107 | looks-right — our note 14 independently counts 4,774 files and 27 patches |

### 2.5 Lean files: definitions and in-file statements

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| L001 | `FORMAL\|Opus142Vacuity.lean\|IsAPOfLengthWith/IsAPOfLength/IsAPOfLengthFree/maxCard\|verbatim copies of upstream b33be91` | — | header | formal-conjectures `AP/Basic.lean` | `Opus142Vacuity.lean` L4–9, L25–35 | looks-right — compared with local `AP/Basic.lean` L44–45, 122–123, 198–199, 218–219; the only difference is dot notation |
| L002 | `FORMAL\|Opus142Vacuity.lean\|isAPOfLengthFree_zero\|every set is 0-AP-free (docstring calls it a negative control)` | — | — | — | L54–59 | looks-right as a lemma (it duplicates upstream `Set.isAPOfLengthFree_zero`); the "negative control" framing is misleading |
| L003 | `FORMAL\|Opus142Vacuity.lean\|free_mono / free_shift\|subsets and downward translates of AP-free sets of naturals stay AP-free` | Helper lemmas | [K] | — | L63–101 | looks-right |
| L004 | `FORMAL\|Opus142Variants.lean\|RatioQuestion\|exists k>=3, r_k/r_{k+1} -> 0` | OPEN | — | Er80 | `Opus142Variants.lean` L43–44 | looks-right (faithful to [Er80]) |
| L005 | `FORMAL\|Opus142Variants.lean\|SomeAdjacentLiminfZero\|some j in [3,64]: for all eps, frequently r_j/r_{j+1} < eps` | "TRUE in the literature, NOT formalized" | — | FRONTIER; ROUND2 O6 | L48–49 | looks-right |
| L006 | `FORMAL\|Opus142Variants.lean\|ExponentExists\|lim loglog(N/r)/loglog N exists` | L3 | — | — | L52–54 | looks-right |
| L007 | `FORMAL\|Opus142Variants.lean\|LogAsymptotic\|log(N/r) ~ c (log N)^beta, 0<beta<1` | L4 | — | — | L57–59 | looks-right |
| L008 | `FORMAL\|Opus142Variants.lean\|OrderOfMagnitudeBehrendType / ParametricAsymptotic\|r =Theta / ~ C N exp(-c (log N)^beta)(log N)^a` | L5/L6 in class | — | — | L62–73 | looks-right — the class excludes periodic-factor answers (the lane says ParametricAsymptotic may be false) |
| L009 | `FORMAL\|Opus142Variants.lean\|RegularVariation\|r(floor(tN))/r(N) -> t for all t>0` | H1 | — | — | L76–77 | looks-right |
| L010 | `FORMAL\|Opus142Bridge.lean\|OAI defs\|HasAP/APFree/extremalNumber/QuantitativeDensityBound/Theorem verbatim from openai/math Model.lean` | — | header | openai/math `Model.lean` | `Opus142Bridge.lean` L14–17, L61–73 | looks-right — `HasAP` matches the corpus challenge file; the rest matches `Model.lean` as quoted in our note 14. `Model.lean` itself is not in the corpus |
| L011 | `FORMAL\|Opus142Bridge.lean\|isAPOfLength_range / apFree_of_free\|OpenAI-style AP is an upstream length-k AP; upstream-free => OpenAI-free for k>=2` | — | [K] | — | L77–103 | looks-right |
| L012 | `FORMAL\|Opus142Bridge.lean\|maxCard_one\|upstream maxCard 1 N = N` | Duplicates upstream `maxCard_one` | [K] | — | L238–243 | looks-right |

### 2.6 Lab code and result details

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| X001 | `COMPUTE\|E10 docstring\|sandwich proof "in DOSSIER section 7"` | — | — | — | `erdos142_lab.py` L304–308 | suspicious (minor) — the proof is in DOSSIER §4 (O4) |
| X002 | `COMPUTE\|E6 docstring\|grid limsup ~1.54 exceeds 2^{1-alpha}` | — | — | — | L223–225 | looks-right — the exact limsup is 2^{α} ≈ 1.5486 |
| X003 | `COMPUTE\|E1 method\|bitmask branch-and-bound, pruning with r(len) of suffixes (translation invariance)` | — | [X] | — | L58–83 | looks-right (static reading) |
| X004 | `COMPUTE\|E3 k=4,5,6\|exact-doubling N: k=4 {1,4,5}; k=5 12 values; k=6 7 values; upper-half means 1.72, 1.89, 1.88` | — | [X] | lab | `lab_stdout.txt` L6 | looks-right |
| X005 | `COMPUTE\|E5 k=4,5,6\|eps=1/2,1/4,1/10 bad counts: k=4 2/55/68; k=5 0/11/36; k=6 0/5/51` | — | [X] | lab | L10 | looks-right |
| X006 | `COMPUTE\|E9 rows\|theta/sqrt(ln N)=0.416, 0.484, 0.570, 0.629, 0.688 at N=16, 32, 64, 128, 211` | — | [N] | lab | L18 | looks-right |
| X007 | `COMPUTE\|round3 T3 windows\|e.g. k=3: lambda=2 [1.25,2]; 3 [2,2.5]; 8 [3.625,5], inside the proven windows` | — | [X] | lab | `round3_results.json` | looks-right |

### 2.7 Data rows used by the corpus

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| V001 | `VALUE\|r_3(14)=8\|OEIS A003002` | Used in O5 | [L] | OEIS | `data/b003002.txt` | looks-right — the first 60 OEIS terms (live) match the lab E1 values |
| V002 | `VALUE\|r_3(16)=8\|OEIS A003002` | E4 | [L] | OEIS | b-file | looks-right |
| V003 | `VALUE\|r_3(20)=9\|OEIS A003002` | O5 | [L] | OEIS | b-file | looks-right |
| V004 | `VALUE\|r_3(28)=11\|OEIS A003002` | O5 | [L] | OEIS | b-file | looks-right |
| V005 | `VALUE\|r_3(32)=13\|OEIS A003002` | E4, E9 | [L] | OEIS | b-file | looks-right |
| V006 | `VALUE\|r_3(40)=15\|OEIS A003002` | O5 | [L] | OEIS | b-file | looks-right |
| V007 | `VALUE\|r_3(64)=20\|OEIS A003002` | E4, E9 | [L] | OEIS | b-file | looks-right |
| V008 | `VALUE\|r_3(104)=28; r_3(208)=42\|OEIS A003002` | E3 minimum ratio 1.5 | [L] | OEIS | b-file | looks-right |
| V009 | `VALUE\|r_3(128)=32\|OEIS A003002` | E4 | [L] | OEIS | b-file | looks-right |
| V010 | `VALUE\|r_3(211)=43\|OEIS A003002 (Cariboni b-file)` | Frontier | [L] | OEIS | b-file | looks-right (and r₃(212) is open between 43 and 44, per Ergezer) |
| V011 | `VALUE\|r_4(128)=53\|OEIS A003003` | E4 | [L] | OEIS | `data/b003003.txt` | looks-right |
| V012 | `VALUE\|r_4(142)=58\|OEIS A003003` | Frontier | [L] | OEIS | b-file | looks-right |
| V013 | `VALUE\|r_5(64)=44\|OEIS A003004` | E4 (k = 5, J = 6) | [L] | OEIS | `data/b003004.txt` | looks-right |
| V014 | `VALUE\|r_5(115)=67\|OEIS A003004` | Frontier | [L] | OEIS | b-file | looks-right |
| V015 | `VALUE\|r_6(128)=87\|OEIS A003005` | E4 | [L] | OEIS | `data/b003005.txt` | looks-right |
| V016 | `VALUE\|r_6(147)=95\|OEIS A003005` | Frontier | [L] | OEIS | b-file | looks-right |
| B301 | `DENSITY\|beta_3(D=1)=2/3` | δ₃(1) | [X] (Codex cert) | Codex `certificates.json` | `lab_results.json` E10 | looks-right — no three consecutive ones gives 2/3 |
| B302 | `DENSITY\|beta_3(D=2)=2/3` | — | [X] | Codex | E10 | looks-right — the pattern 110 avoids steps 1–2 |
| B303 | `DENSITY\|beta_3(D=3)=1/2` | — | [X] | Codex | E10 | looks-right — 1100 avoids steps ≤ 3; sandwich-consistent |
| B304 | `DENSITY\|beta_3(D=4)=4/9` | — | [X] | Codex | E10 | looks-right (sandwich-consistent; Codex-owned) |
| B305 | `DENSITY\|beta_3(D=5)=4/9` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B306 | `DENSITY\|beta_3(D=6)=4/9` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B307 | `DENSITY\|beta_3(D=7)=4/9` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B308 | `DENSITY\|beta_3(D=8)=4/9` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B309 | `DENSITY\|beta_3(D=9)=2/5` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B310 | `DENSITY\|beta_3(D=10)=4/11` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B311 | `DENSITY\|beta_3(D=11)=1/3` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B312 | `DENSITY\|beta_3(D=12)=56/177` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B313 | `DENSITY\|beta_3(D=13)=6/19` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B314 | `DENSITY\|beta_4(D=1)=3/4` | — | [X] | Codex | E10 | looks-right (trivial) |
| B315 | `DENSITY\|beta_4(D=2)=2/3` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B316 | `DENSITY\|beta_4(D=3)=2/3` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B317 | `DENSITY\|beta_4(D=4)=3/5` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B318 | `DENSITY\|beta_4(D=5)=4/7` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B319 | `DENSITY\|beta_4(D=6)=4/7` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B320 | `DENSITY\|beta_5(D=1)=4/5` | — | [X] | Codex | E10 | looks-right (trivial) |
| B321 | `DENSITY\|beta_5(D=2)=4/5` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B322 | `DENSITY\|beta_5(D=3)=4/5` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B323 | `DENSITY\|beta_5(D=4)=4/5` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |
| B324 | `DENSITY\|beta_5(D=5)=2/3` | — | [X] | Codex | E10 | looks-right (sandwich-consistent) |

(The δ_k(D) values are the Codex lane's certificates, re-used by E10. The current `erdos142-codex-computation/certificates.json` still has the same 24 rows.)

### 2.8 Process files

| ID | Key | Claim (short) | Their label | Source they cite | Location | Flag — reason |
|---|---|---|---|---|---|---|
| P001 | `META\|MANIFEST.sha256\|hashes for 58 corpus paths incl. local-only sources` | Integrity record | — | — | `MANIFEST.sha256` | suspicious (stale) — the `DOSSIER_ROUND3.md` hash no longer matches, and the support-request file is missing |
| P002 | `META\|.gitignore\|third-party sources kept locally, not redistributed` | — | — | — | `.gitignore` L1–8 | looks-right — 25 ignored files. Two third-party files stay tracked (the LeanAPAP README and the Zenodo JSON) |
| P003 | `META\|support request\|ask GitHub to GC dereferenced commits holding purged files; old SHAs and 25 paths listed` | Prepared text | — | — | `round3_GITHUB_SUPPORT_REQUEST.txt` | looks-right — consistent with the reflog. It names the user's account; the purged objects also persist in the shared local clone |

**Row count:** 139 (C) + 30 (D) + 46 (S) + 34 (R) + 12 (L) + 7 (X) + 16 (V) + 24 (B) + 3 (P) = **311 claim rows**.

---

## 3. Computations: what was run, inputs, outputs, verification, reproducibility (from their own docs)

### 3.1 Round-1 lab: `lab/erdos142_lab.py` (E1–E10)

- **Command (their doc):** `uv run --no-project --with numpy python erdos142_lab.py`.
- **Inputs:**
  - `data/b003002.txt` to `b003005.txt` (OEIS b-files: r₃ to N = 211, r₄ to 142, r₅ to 115, r₆ to 147).
  - E10 also reads `../erdos142-codex-computation/certificates.json`, the **Codex lane's** 24 δ_k(D) certificates. That is a cross-lane, moving dependency (their G37).
- **Outputs:** `lab/lab_results.json` (full) and `lab/lab_stdout.txt` (each experiment truncated to 1500 characters).
- **Methods:**
  - E1: exact bitmask branch-and-bound, compared with OEIS.
  - E2–E5, E7, E10: exact `Fraction` arithmetic.
  - E6: exact digit DP, plus a float grid.
  - E8: float64 FFT sphere-point counts over 383 (d, m) pairs with span ≤ 10^{10}.
  - E9: floats.
- **Verification built in:**
  - E1 cross-checks against OEIS (0 mismatches).
  - E4 has an exact identity assert.
  - E10 checks the sandwich inequalities exactly.
  - Labels separate [X] from [N].
- **Reproducibility:** deterministic as documented. E10 depends on another lane's file, which still holds the same 24 rows. No timing or Python version is recorded.
- **Re-runs of other lanes' code (the lane did this, not me):**
  - Codex `finite_range.py verify` passed.
  - Codex `half_extension.py` was re-run to `lab/half_extension_rerun.json`. I confirmed the output is byte-identical to the root `half_extension.json`.

### 3.2 Round-2 lab: `lab/round2_lab.py`

- **What it is.** The ramp countermodel U(n) = ⌈n·e^{−Φ(log n)}⌉ with Φ(t) = a((1+t)^γ − 1) + b·Σ_i min(1, max(0, t − 2^i)). Parameters: a = 0.3, γ = 0.5, b = 0.5, ramps at 2^i < 40, ε = 0.3.
- **R1:** monotonicity and increments up to 4·10⁶. Subadditivity on all pairs ≤ 2500 (maximum violation 0) and on 2·10⁶ seeded random pairs (maximum value −1, so no violation).
- **R2:** bad-set natural and log densities for ramps at t = 8 and 16, with X/e^{2^i} ∈ {0.5, 1, 1.96, 3, 8}.
- **Analytic prediction:** 0.6476.
- **Output:** `lab/round2_results.json`. Float64, seed = 1, reproducible as documented.
- **My static check.** The properties of U that the "no-go" needs are provable for all n, not just in the tested range: h(n)/n = e^{−Φ(log n)} is nonincreasing, Φ′ ≤ aγ + b < 1, and ceilings preserve subadditivity.

### 3.3 Round-3 lab: `lab/round3_lab.py`

- **What it checks:** exact checks on the OEIS data.
  - T1: the product inequality r_k((2M−1)N) ≥ r_k(M)·r_k(N).
  - T2: the gapped superadditivity.
  - T3: pointwise ratio windows for λ = 2..8 against [r_k(⌊(λ+1)/2⌋), λ].
- **Output:** `lab/round3_results.json`. No violations; 28 tight T1 cases for k = 3.
- **Reproducibility:** deterministic (`uv run --no-project python round3_lab.py`).

### 3.4 Lean builds

- **Toolchain.** Every build was `lake env lean <file>` run inside a local `formal-conjectures` checkout (Lean v4.33.1 and its pinned Mathlib). That checkout exists at `<project root>/../../ANTIGRAVITY/formal-conjectures` (HEAD `b33be91`).
- **Vacuity:** `lean/lean_output.txt` holds 7 `#print axioms` lines and `exit=0`. It records no command, toolchain or time.
- **Variants:** `lean/variants_output.txt` holds 2 axiom lines and `exit=0`.
- **Bridge:** `lean/bridge_output.txt` records:
  - the command;
  - the timestamp 2026-11-29T23:53:52-08:00;
  - exit 0;
  - the source SHA-256, which matches the file;
  - a count of 4 "sorry/admit/native_decide/axiom" tokens, all of them in the header comment;
  - 9 axiom lines, all `[propext, Classical.choice, Quot.sound]`.
- **Tamper control:** `lean/tamper_output.txt` shows the expected type-mismatch failure and `exit=1`.
- **Not done:**
  - no multi-kernel replay, no lean4checker, no nanoda;
  - no build of openai/math (a trusted build is "running", per ROUND3 §7);
  - no build of LeanAPAP (it ran out of memory and was re-queued, per G75).
- **Reproducibility** needs that exact checkout; the logs show Windows paths.

### 3.5 Source acquisition

- **Downloads.** On 2026-11-30 UTC the lane downloaded arXiv PDF/HTML/abstract pages, the Zenodo PDF and JSON, the Diderot page plus its PDF and `.tex`, and the LeanAPAP README, tarball and site (SOURCE_AUDIT §0, which records SHA-256).
- **Extraction:** pypdf, plus HTML-to-text.
- **Integrity:** the Kıral MD5 was checked against Zenodo (I confirmed it).
- **Round 1:** the OpenAI preprint PDF and a text extraction, plus six openai/math Lean/JSON files at `3344da59`.
- **Web searches:** two searches for O1′ novelty and one "web search summary" (LeanAPAP upstreaming). These are not reproducible as recorded.

### 3.6 What I did not do

I ran none of these. Everything above is from the corpus's own logs and documentation, plus my static reading.

### 3.7 The Lean vacuity finding: exactly what is proved, and would it compile?

**Upstream statement, as it stands** (local `FormalConjectures/ErdosProblems/142.lean` at `b33be91`):

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard
def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry
@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by sorry
@[category research open, AMS 11]
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by sorry
def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry   -- theorem: r k =Θ answer
def erdos_142.variants.three.answer : ℕ → ℝ := sorry             -- theorem: r 3 ~ answer
-- TODO(firsching): at known upper bounds for small k
```

**What `lean/Opus142Vacuity.lean` proves.** It imports only Mathlib, in namespace `Opus142`.

1. It re-declares verbatim copies of `IsAPOfLengthWith`, `IsAPOfLength`, `IsAPOfLengthFree` and `maxCard`, with `noncomputable abbrev r := maxCard`.
   - I compared them with the local upstream `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. The bodies are identical; only `(S : Set ℕ).IsAPOfLengthFree k` is written as `IsAPOfLengthFree (S : Set ℕ) k`.
2. `erdos_142_with_tautological_answer (k) : (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ))`, by `IsEquivalent.refl`.
3. `erdos_142_exists_answer (k) : ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f`, by `⟨_, IsEquivalent.refl⟩`.
4. `erdos_142_isTheta_with_tautological_answer (k) : (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ))`, by `isTheta_refl`.
5. `isAPOfLengthFree_zero`: every set is 0-AP-free. The docstring calls it a "negative control", but it tests no wrong answer, and it duplicates upstream's `Set.isAPOfLengthFree_zero`.
6. Substantive lemmas (genuine, non-trivial and correct):
   - helpers `free_mono`, `maxCard_bdd`, `card_le_maxCard` and `free_shift` (a translate of an AP-free set of naturals stays AP-free);
   - **`maxCard_add_le`**: maxCard k (M+N) ≤ maxCard k M + maxCard k N, for every k, the degenerate ones included;
   - `maxCard_two_mul_le`;
   - `maxCard_le`: maxCard k N ≤ N;
   - `badCount`;
   - **`sparse_defect`**: b^{bad}·maxCard k (2^J) ≤ a^{bad}·2^J for all a, b, J;
   - an `example` showing that the content of `sparse_defect` needs a < b.

**What it does *not* prove.**

- It never mentions `Erdos142.erdos_142` or any `erdos_142.*.answer`, and it cannot. Those answers are `def … := sorry` constants that cannot be instantiated without editing upstream.
- So "upstream `erdos_142` becomes `IsEquivalent.refl` once `answer := r`" is a meta-level observation that is true by inspection. It is not a kernel-checked fact about the upstream declarations.
- `variants.three` gets no theorem of its own (it is the k = 3 instance of item 2).
- Nothing is shown about `variants.lower`, which is a genuine, non-tautological little-o statement.
- Because the file copies definitions instead of importing them, it would not notice a future upstream change.

**What the finding means.**

- Every `@[question value]` problem in formal-conjectures has this shape. Upstream `AGENTS.md` (lines 39–41) says the unknown is stated as `<theorem>.answer := sorry` and that "A tautological value is not a mathematical solution."
- So F1/G02 is not a hole in the Lean statement. It is the documented convention that meaning lives in the informal requirement of a closed form. The lane reached the same conclusion in round 3 (G68).
- The labels in round 1 and the seats file ("hole", "proof-checked", F8/G11 "site lists #142 as formalised for vacuous content") overstate it, and F8/G11 was never retracted.

**Would it compile as written?** Static reading: **yes, with high but not absolute confidence**, under the recorded environment (Lean v4.33.1 and the formal-conjectures-pinned Mathlib).

- I grepped the pinned Mathlib and found every non-trivial name the file uses:
  - `Set.mem_ofPred_eq` (`Data/Set/Operations.lean` L80; a 2026 name, so the file would **fail on an older Mathlib** that has only `Set.mem_setOf_eq`);
  - `Finset.card_filter_add_card_filter_not`, `Finset.range_add_one`, `Finset.card_insert_of_notMem`, `Finset.filter_insert`, `Finset.card_image_of_injOn`;
  - `csSup_le'`, `le_csSup`, `IsEquivalent.refl`, `isTheta_refl`, `ENat.card_congr`.
  - `add_left_injective` is generated by `to_additive`, so it cannot be text-grepped; it is standard.
- The set-builder in `maxCard_bdd` is the expansion of the binder-pattern set in `maxCard`, so `le_csSup … ⟨S, hS, hf, rfl⟩` typechecks by unfolding.
- The tactic steps look sound:
  - `omega` with nonlinear `m*d` atoms;
  - `ring` on ℕ with symbolic exponents;
  - `rw [Finset.card_insert_of_notMem (by simp)]`, where the `by` block is elaborated after unification inside `rw`;
  - the base case closed by `simpa [badCount] using maxCard_le k 1`.
- There is no `sorry`, `admit`, `native_decide` or `axiom` in the code; "sorry" appears only in a block comment.
- The recorded log (`exit=0`, standard axioms only) agrees.
- **Residual uncertainty:** exactly how `simp`/`simpa`/`omega` behave cannot be guaranteed without running Lean, and I did not run it.

### 3.8 The bridge and the variants library (static reading)

**`Opus142Bridge.lean`**

- It copies the formal-conjectures definitions (namespace `Opus142B`) and the OpenAI definitions (namespace `Opus142B.OAI`; upstream they live in `OAI.Erdos3`).
- `QuantitativeDensityBound` is word-for-word the `Model.lean` text quoted in our note 14:

  ```lean
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
    (extremalNumber k N : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
  ```
- **The proof chain is correct:**
  1. An OpenAI AP (d > 0, k terms) is an upstream length-k AP (`ENat.card` = k, by injectivity).
  2. So, for k ≥ 2, upstream-free implies OpenAI-free, hence maxCard ≤ extremalNumber.
  3. C·N·exp(−c(log log N)^{1+η}) = o(N/log N), proved via `tendsto_sub_mul_rpow_atBot`. The name `tendsto_atBot_mono'` exists in the pinned Mathlib through `@[to_dual]` on `tendsto_atTop_mono'` (`Order/Filter/AtTopBot/Tendsto.lean` L67), though it cannot be text-grepped.
  4. The k = 2 case is trivial, because maxCard 2 N ≤ 1.
  5. An adversarial theorem shows the k = 1 statement is false.
- **Conclusion:** it would compile under the recorded environment, and the conclusion is exactly upstream `erdos_142.variants.lower`, stated on the copy.
- **Caveats (beyond the lane's G71):**
  - The theorem relates *copies*. Linking it to OpenAI's actual `manuscriptQuantitativeDensityTheorem` needs both libraries in one Lean environment. They are pinned to different toolchains (v4.33.1 vs v4.34.1) and different Mathlib commits, so a port is required.
  - `Model.lean` is not in the corpus. Its fidelity rests on the lane's statement and on our own note.

**`Opus142Variants.lean`**

- These are `Prop` definitions, with two trivial theorems.
- `IsEquivalent.isTheta` exists (`AsymptoticEquivalent.lean` L82), and `⌊t * N⌋₊` is standard.
- It would compile; the log agrees.
- The definitions are faithful to the intended rungs. `ParametricAsymptotic` deliberately excludes periodic-factor answers.

---

## 4. Unique contributions (things a careful literature dossier would probably not have)

1. **Kernel-checked Lean against the verbatim upstream definitions:**
   - subadditivity of formal-conjectures' `maxCard` (`maxCard_add_le`);
   - the ℕ-form sparse-defect inequality (`sparse_defect`);
   - `maxCard ≤ extremalNumber` for k ≥ 2;
   - the conditional bridge OpenAI `QuantitativeDensityTheorem` ⇒ `erdos_142.variants.lower` for all k > 1, with a proof that k = 1 fails;
   - a non-vacuous statement library (`RatioQuestion`, `SomeAdjacentLiminfZero`, `ExponentExists`, `LogAsymptotic`, `OrderOfMagnitudeBehrendType`, `ParametricAsymptotic`, `RegularVariation`).
2. **Statement-fidelity findings:**
   - `variants.lower` is misnamed (it states an upper bound);
   - the extremal functions disagree at k ∈ {0, 1};
   - `#8176` item 1 is stale;
   - the ratio question [Er80] is not formalised.
   - These are **filed upstream as formal-conjectures #8740**, which I verified: open, AI assistance disclosed.
3. **A primary-source audit of 2026 preprints.** I verified the key points against the local v3 text.
   - **Raghavan v3 printed errors:** Theorem 4.9 is false as printed (explicit counterexample A = M = L = {0}, S = {s}); Lemma 4.4 has u∗u where it needs u∘u; O(L(σ)) is ill-typed for σ > 1.
   - **Raghavan abstract and downstream:** the abstract states a weaker (log log N)^{−1} than Theorem 1.4's (log log N)^{−1/6}, and MOR cite the weaker form.
   - **Kıral:** the Zenodo record and MD5 check out, the manuscript is AI-generated, and Remark 4.7 cites a missing repository.
   - **Pollard–Codex:** its engine is the dyadic telescoping of O1.
   - **BLS:** the "infinitely many n" restriction comes from Lemma 3.2.
   - **LeanAPAP:** the integer theorem is still `sorry`, and the README has a 1/9 vs 1/12 tension.
4. **Elementary theorems with proofs** (correct on my reading; may be folklore):
   - O1 (sparse dyadic defects; log-density form);
   - O1′ (uniform regular variation off a log-null set);
   - N02 (a provable no-go for natural density within the elementary class, via the ramp countermodel);
   - O3 and its unlock table (r₃ = o(r_k) for k ≥ 65);
   - O6 (an adjacent ratio tends to 0 on upper density ≥ 1/62);
   - O4 (step-bounded sandwich);
   - P1 (Matuszewska indices both 1, uniformly);
   - P2 (block-and-gap inequalities cap at log₃2).
5. **Framings useful for a reconciler:**
   - the consequence ladder L0–L6;
   - the regular-variation gate H1 (necessary for every regularly varying answer);
   - the "computability trap";
   - the pre-asymptotic horizon N ≈ e^{1000};
   - the arithmetical-hierarchy map of the rungs (with the errors noted in §5);
   - a speculative dimension-budget map for 1/β₃;
   - a reverse portal: an L4 answer to #142 would imply all-n Cameron–Erdős counting via Pollard–Codex.
6. **Computational artefacts:**
   - an independent exact solver cross-check against OEIS;
   - the exact dyadic identity;
   - exact Salem–Spencer log-periodic constants (1, 1.2915, limsup 1.549);
   - Behrend parameter-sawtooth numerics (22 local maxima up to 10^{10});
   - non-nesting of k = 3 extremisers (from the Codex data);
   - the O4 sandwich checked on all 24 Codex δ certificates;
   - numerics for the ramp countermodel;
   - product and gapped inequality checks.
7. **Operational knowledge:**
   - openai/math patches fail on Windows with `core.autocrlf=true` (G76);
   - Mathlib-scale builds in parallel exhaust shared memory (G75);
   - the precise OpenAI comparator scope (`enable_nanoda: false`; only the reciprocal theorem is comparator-pinned).

---

## 5. Suspected errors, overclaims and stale information

### 5.1 Findings (most consequential first)

1. **The vacuity is overclaimed (C011, C047, C080, round-1 F1/F8, the seats file's FO01 "proof-checked hole").**
   - The [K] label covers only `IsEquivalent.refl` on a local copy; no upstream object is touched (§3.7).
   - The phenomenon is upstream's documented convention (AGENTS.md L39–41).
   - The lane downgraded F1 in G68, but F8/G11 ("the site lists #142 as formalised for vacuous content") and the seats file were not updated.
2. **The Π₁ independence statement is wrong (R028).** "Π₃/Σ₄ sentences can in principle be independent of ZFC, unlike the Π₁ explicit-constant bounds."
   - Π₁ sentences can be ZFC-independent; Con(ZFC) is the standard example.
   - What is true is that a *false* Π₁ sentence is refutable.
3. **The "uncanny inversion" contradicts the lane's own table (R029).**
   - It claims the Kıral, OpenAI and Pollard–Codex results "can be partly sanity-tested".
   - But Kıral's Theorem 1.2 and OpenAI's Theorem 1.1 have existential constants (Σ₂), and Pollard–Codex is a density statement. The lane's own table marks both kinds as not finitely refutable.
4. **The L3 classification is not sharp (R026).** The existence of a limit of a computable real sequence is Π₃ (Cauchy criterion), not Σ₄.
5. **O5 overgeneralises (C073).**
   - "Greedy or inductive constructions cannot be asymptotically optimal" is inferred from k = 3 data with m ≤ 20.
   - In the same file, some optimal halves extend to the full optimum for k = 4 and 5.
6. **The prize inversion is unsupported (C110, C016, G31).**
   - The DB lists #142 at **$10000** and #3 at $5000.
   - The "inversion" uses an unconfirmed "$1000 [Er97c]" figure.
7. **The dimension-budget table is speculative and internally inconsistent (R013).**
   - The Raghavan row's split (rank L⁵·log L, radius loss ~L) disagrees with the lane's own audit (final rank O(L⁵), log(1/radius) O(L log L)).
   - The Kelley–Meka and Bloom–Sisask rows are "[R-derived]". It is labelled speculation, correctly.
8. **Small misreports of the lane's own data:**
   - E7 ranges (C133): the minimum of r₄/r₅ is 0.656 and of r₅/r₆ is 0.80, not 0.69 and 0.87.
   - E4 (C053): k = 5 was checked only to 2^6.
   - "46-item ledger" (C013, C120): there are 47 items.
   - The E10 docstring points to "DOSSIER section 7" (X001); the proof is in §4.
   - α_{1/2} ≈ 0.5639, not 0.562 (R009).
9. **N02's "elementary class" omits the product (digit) inequality**, which r_k satisfies (round-3 P1 lemma).
   - The round-3 synthesis (R011) combines N02 with P1 without checking that the ramp countermodel satisfies the product inequality.
   - Heuristically it nearly does, so the combination is probably fine; it is unproved.
10. **The erratum mixes errors with a non-error (R003).** It includes "abstract vs Thm 1.4 log log power" as an erratum point. The lane's own audit (S015) calls the two compatible: the abstract states a weaker, implied bound.
11. **The stale MANIFEST (P001)** does not match the current `DOSSIER_ROUND3.md`, and it omits `round3_GITHUB_SUPPORT_REQUEST.txt`.
12. **The LeanAPAP README "mismatch" is one-sided (S040).** The README itself says 1/12 in "The source" and 1/9 under "Content of this project". The inconsistency is inside the README as well as between the README and the Lean code.
13. **Stale or weaker statements in round 1, superseded later (fine, but watch when reconciling):**
    - Raghavan is given as (log log N)^{−1} (C029), but Theorem 1.4 is (log log N)^{−1/6} (G57).
    - G39, G40 and G44 were closed in round 2.
    - F5 was resolved as a conditional bridge in round 3.
14. **Loose wording:**
    - "#140-for-all-k" (C008): #140 is the k = 3 problem.
    - "Elkin: extra (log N)^{1/4} factor" (C034).
    - O'Bryant's log base is not stated (C036).
    - Mapping a site handle to a real name (C012) is inference.
15. **Extraordinary, unverified ecosystem claims (C106):** OpenAI's "Hadwiger counterexample" and "VP ≠ VNP", both labelled [C]. They should not propagate.
16. **No hallucinated citations.** Every reference I could check exists: Raghavan, EHPS, MOR, Ergezer, Kıral, OEIS and the formal-conjectures issues. The Pollard–Codex and LeanAPAP captures exist locally.

### 5.2 Primary-source verification log (10 checks, 2026-11-30)

| # | Item checked | Source | Outcome |
|---|---|---|---|
| V1 | #142 status, prize and formalisation flag; #3 prize and status (C001, C007, C016, C110, C080) | `teorth/erdosproblems` `data/problems.yaml`. `erdosproblems.com/142` returned HTTP 403 | #142: prize "$10000", status "open", formalized "yes" (the DB's own "formal status" says "unformalized", an internal inconsistency in the DB). #3: "$5000", "open (Lean)", with a note that the Lean link is not human-reviewed. **This contradicts the prize-inversion angle**; everything else is consistent |
| V2 | Raghavan bound and history (C029, S014) | arxiv.org/abs/2603.27045 | Confirmed: abstract with (log log N)^{−1}; v1 27 Mar, v2 1 May, v3 15 May 2026; no v4 |
| V3 | EHPS (C035, C091) | arxiv.org/abs/2406.12290 | Confirmed: "first improvement upon … Behrend … beyond lower-order factors (… first quasipolynomial improvement)"; (cp)^n with c > 1/2 over F_p^n; it replaces arXiv:2401.12802 and arXiv:2401.16106 |
| V4 | OEIS ranges and the computational frontier (C021, C103) | oeis.org/A003002 | Confirmed: b-file "n = 0..211" (Cariboni); first 60 terms equal the lab E1 values; the LINKS section cites Ergezer arXiv:2606.04016 |
| V5 | Ergezer citation (C104) | arxiv.org/abs/2606.04016 | Exists: 31 May 2026, cs.LO, witness-split search at N = 212 (r₃(212) is 43 or 44). Not hallucinated |
| V6 | Morris–Ortega–Rué (D005, S030–S033) | arxiv.org/abs/2607.17746 | Confirmed: v1 only (20 Jul 2026), 30 pages; the abstract matches Thms 1.3 and 1.4 as quoted |
| V7 | Kıral preprint (S001–S004, S012) | zenodo.org/records/24643030 | Exists: 29 Nov 2026, CC-BY-4.0, one 464.3 kB PDF; the description matches. The record page carries no AI statement (the PDF does); the local MD5 matches |
| V8 | Upstream issue filed by the lane (R004) | github.com/google-deepmind/formal-conjectures/issues/8740 | Exists, open, content as described (ratio variant, rename, bridge status, stale #8176 item), AI assistance disclosed; no maintainer reply yet |
| V9 | `#8176` staleness (R016, G69) | …/formal-conjectures/issues/8176 | Exists, open (22 Nov 2026, label "misformalization"); item 1 is the missing-k `answer` problem. The local `142.lean` at `b33be91` already has `answer (k : ℕ)`, so item 1 is stale, as claimed |
| V10 | Tautology is documented policy (C011, R017, G68) | formal-conjectures `AGENTS.md` (local clone at `b33be91`) | Confirmed verbatim at L39–41 |

### 5.3 Static cross-checks (local, read-only; in addition to the 10)

- The local `formal-conjectures` HEAD is `b33be91` with toolchain v4.33.1, matching the corpus.
- `142.lean` matches the quoted statements, the F2/F3/F10 observations and the `answer (k)` signature.
- The `AP/Basic.lean` definitions match the corpus's verbatim copies.
- The pinned Mathlib has every lemma name used by the three Lean files (§3.7–3.8), plus `roth_lower_bound`, `roth_3ap_theorem_nat` and `rothNumberNat_isLittleO_id`. Its `AP/Three` directory contains only `Behrend.lean` and `Defs.lean`.
- Against the local Raghavan v3 text: Thm 1.4 has (log log N)^{−1/6}; Thm 4.9 reads as quoted; Lemma 4.4 uses ∗ where ∘ is needed; L(α) = log(2/α) is defined only on (0, 1].
- The local OpenAI text, Thm 1.1 (L147–158), matches C005.

---

## 6. Their gap / blindspot ledgers and open questions (faithful copy, deduplicated)

Text is copied from the corpus. "Dedup" notes map duplicates; closures and reclassifications are the lane's own.

### 6.1 Round 1 (`DOSSIER.md` §10, plus F10 from §5)

| ID | Class | Finding (verbatim) | Dedup / later status |
|---|---|---|---|
| G01 | hole | "Asymptotic formula" undefined; tautology r ~ r (§3) | Reframed by G68 (convention) |
| G02 | hole | formal-conjectures statement vacuous once answer := r **[K]** (F1) | = F1 = FO01; **reclassified by G68** to a documented convention |
| G03 | bug | `variants.lower` misnamed (F2) | = F2; filed in #8740 |
| G04 | issue | no k ≥ 3 guard in `erdos_142` (F3) | = F3 (also raised in #8176) |
| G05 | conflict | OpenAI vs upstream extremal function disagree at k ≤ 1 (F4) | = F4 |
| G06 | gap | no bridge closing `variants.lower` from OpenAI Lean (F5) | = F5; closed *conditionally* by the round-3 bridge, with G71 remaining |
| G07 | concern | OpenAI paper vs Lean fidelity mismatch (F6) | = F6 |
| G08 | concern | OpenAI Lean not independently multi-kernel replayed; nanoda disabled (F9) | = F9; see G71, G76 |
| G09 | concern | OpenAI 198-page proof unrefereed; no independent expert check reported | — |
| G10 | gap | ratio question r_k/r_{k+1} → 0 unformalized (F7) | = F7; filed in #8740 |
| G11 | blindspot | site lists #142 as "formalised" (F8) | = F8; not retracted after G68 (see §5.1 item 1) |
| G12 | problem | order of magnitude unknown for every k ≥ 3 (L5) | — |
| G13 | problem | existence of exponent β₃ unknown (L3) | — |
| G14 | problem | gap 1/6 ≤ β₃ ≤ 1/2 | — |
| G15 | problem | no Kelley–Meka-type bound with explicit exponent for any k ≥ 4 | — |
| G16 | gap | ε_k in OpenAI theorem not explicit, so it is useless for O3-type comparisons | — |
| G17 | problem | regular variation H1 open (O2) | Sharpened by G48, G65, G72 |
| G18 | dilemma | whether periodic factors P(√log N) count as a "formula" (§3 item 5) | — |
| G19 | blindspot | possible negative answer (no asymptotic) rarely considered (the forum user jleng01; inferred name redacted 2026-11-30) | — |
| G20 | problem | r₃/r₄ → 0 blocked by the shape barrier (O3) | — |
| G21 | problem | r_k/r_{k+1} for non-power-of-two transitions needs constant-level precision (O3) | — |
| G22 | gap | EHPS constant for 4-AP-free sets vs 3-AP-free: is any 4-AP construction strictly better than r₃'s? | — |
| G23 | blindspot | small-N data are pre-asymptotic: doubling ratio 1.6 instead of 2 (E3, E9) | — |
| G24 | blindspot | computational horizon N ≈ e^{1000} needed to discriminate exponents (§6) | — |
| G25 | issue | extremizers do not nest (O5), so inductive constructions fail | Overgeneralised (§5.1 item 5) |
| G26 | concern | Behrend-type optimization produces sawtooth oscillation (E8) and possibly in r_k itself | — |
| G27 | gap | uniformity in k and the regime k = k(N) are unexplored | — |
| G28 | gap | transfer [N] ↔ ℤ_N loses constants; no exact-constant transfer theorem | — |
| G29 | blindspot | ergodic and compactness methods are structurally incapable of L4–L6 | — |
| G30 | problem | finite-field analogue also lacks an asymptotic (base unknown) | — |
| G31 | conflict | prize values $1000 / $5000 / $10000 inconsistent across sources | DB: #142 $10000, #3 $5000 (§5.2 V1) |
| G32 | issue | the sparse-defect theorem (O1) gives log density; natural density version not proved | Answered negatively within the elementary class by N02 / G49 |
| G33 | gap | is r_k(N)/N eventually monotone along some explicit sequence? (unknown; no data trend visible) | — |
| G34 | gap | #201 (R₃/G₃ → 1) interacts with #142; no joint analysis exists | — |
| G35 | gap | no Lean formalization of Kelley–Meka / Raghavan in Mathlib (LeanAPAP status not checked this session) | Checked in round 2: G61, R2-L01 |
| G36 | error | Lab note in the first draft cited 2^{1−α} ≈ 1.2920; corrected to 1.2915 (logged for transparency) | Self-corrected |
| G37 | concern | the Codex certificate set changed during this session (24 rows: k=3 up to D=13); cross-agent files are moving targets | Still 24 rows at my snapshot |
| G38 | gap | novelty search for O1–O5 not yet done (likely folklore) | Partly done (D009) |
| G39 | concern | the EHPS exact constant was not verified from the PDF; secondary sources were garbled | Closed in round 2 (FRONTIER) |
| G40 | concern | the O'Bryant formula is verified via a secondary summary only, not the PDF | Closed in round 2 (FRONTIER) |
| G41 | gap | lower-bound analogue of Raghavan's iteration (any structural reason Behrend is optimal?) is wholly absent | Related: G66 |
| G42 | blindspot | no heuristic or probabilistic model predicts β₃; "Behrend is sharp" is folklore belief, not a conjecture with evidence | Related: G66; "unclaimed" in round 2 |
| G43 | issue | `erdos_142.variants.three` is redundant with `erdos_142 3` | — |
| G44 | concern | our reading that Balogh–Liu–Sharifzadeh's "infinitely many n" reflects irregularity of r_k is unverified | Closed or confirmed in round 2 (R2-B01) |
| G45 | dilemma | multi-agent overlap: Astra / Fable / Neon / OpenCode may duplicate O1–O5; need claim IDs (§11) | Confirmed in round 2 |
| G46 | blindspot | AI-generated "solutions" to #142 are likely; the vacuity of the Lean statement makes fake "formal proofs" trivial to produce | Tempered by G68 (repo policy rejects tautological answers) |
| G47 | error | First-draft O3 unlock table was shifted by one column (corrected before release; logged for transparency) | Self-corrected |
| F10 | gap | Upstream `TODO(firsching)`: known small-k upper bounds not yet added | Confirmed at `142.lean` L68 |

### 6.2 Round 2 (`DOSSIER_ROUND2.md` §7 and §9.2)

| ID | Class | Finding (verbatim) | Dedup |
|---|---|---|---|
| G48 | gap | Pointwise H1 (regular variation) is exactly O1′'s exceptional set; open | Refines G17 |
| G49 | blindspot | Natural-density upgrades of any telescoping result are impossible from elementary properties (N02); prior notes did not separate log vs natural density | Answers G32 (negative, within the class) |
| G50 | gap | No AP-specific superadditivity inequality is known; it is the missing ingredient for upgrading O1′ | Sharpened as G65 |
| G51 | problem | O6's index j ∈ [3,64] is not identified; even its parity or power-of-two position is unknown | — |
| G52 | concern | O6's conditional all-k extension depends on the unrefereed OpenAI ε_k (paper-only) | — |
| G53 | issue | Upstream formal-conjectures has no non-vacuous variant; the Opus142Variants library is a candidate fix, not yet proposed upstream | Partly addressed by #8740 (ratio variant only) |
| G54 | concern | All Lean here is single-kernel, Mathlib-based, Lean v4.33.1 (upstream toolchain), not the six-kernel zero-Mathlib v4.35.0 standard | Same as the round-1 §12 note |
| G55 | dilemma | Seat bookkeeping: the merge protocol assigns prefix `F` to the Fable seat, shared by Fable 5.2 and Opus 5.5; this lane uses `FO` ids in `seats/opus-report.md` to avoid collisions | — |
| G56 | gap | The O1′ framework applies verbatim to f_{k,D} (step-bounded) and to any subadditive N^{1−o(1)} extremal function; not yet cross-checked against SCALE_COMPARISON's proof for constant agreement | — |
| G57 | conflict | Raghavan v3 abstract vs Theorem 1.4 log log powers (−1 vs −1/6); downstream papers cite the weaker one | = R2-R01 + R2-P07 |
| G58 | bug | Raghavan v3 Theorem 4.9 false as printed (fixable); Lemma 4.4 u∗u/u∘u typo; ill-typed O(L(σ)) | = R2-R02 + R2-R03 + R2-R04 |
| G59 | concern | Kıral's proof depends on unaudited Raghavan black boxes, including the very lemma family with the printed errors in G58 | ≈ R2-K02 |
| G60 | issue | LeanAPAP README (1/9) vs Lean statement (1/12) mismatch; integer theorem still `sorry` | = R2-L02 (+ R2-L01) |
| G61 | gap | No kernel-checked quasipolynomial upper bound on r₃ exists anywhere (Mathlib, LeanAPAP); the only kernel-checked all-k bound is OpenAI's (log log N)^{1+η} [C] | = R2-L01 |
| G62 | derived-gap | #142 (L4 or stronger) ⟹ all-n Cameron–Erdős counting, via Pollard–Codex [C]: an unexplored reverse portal | = R2-P04 |
| G63 | dilemma | Credit and priority among AI-generated 2026 manuscripts (Pollard–Codex, Kıral, OpenAI) and this lane's re-derivations: all unreviewed, all overlapping | — |

### 6.3 Round 3 (`DOSSIER_ROUND3.md` §6, current)

| ID | Class | Finding (verbatim) | Dedup |
|---|---|---|---|
| G64 | concern | Purged files may stay reachable on GitHub by old SHA until GitHub GC; full purge needs a Support request; any clone made before 23:51 PST still has them | The shared local clone still holds them through the reflog (my check) |
| G65 | gap | H1 reduces to a fixed-ratio AP-specific superadditivity r(λN) ≥ (λ−o(1))r(N); block-and-gap inequalities provably cap at log₃2 (P2) | Sharpens G50 |
| G66 | blindspot | The "Behrend is sharp" belief has no stated accounting argument; the dimension-budget identity (§3) is the first explicit form here, and it is speculation | Related: G41, G42 |
| G67 | gap | Iterating Kıral's spectral split could lower 1/β below 6; untested | — |
| G68 | error | Round-1 F1 was presented as a hole; upstream policy already declares tautological values non-solutions. Reclassified as a documented convention; the reports #5628 / #8176 predate ours | Reclassifies G01, G02, F1 |
| G69 | issue | Upstream #8176 item 1 is stale (already fixed at b33be91) | Verified (V9) |
| G70 | concern | The erratum was sent on the owner's standing instruction; its correctness rests on our reading of v3 (counterexample re-verified; the other points are typo-level) | See §5.1 item 10 |
| G71 | gap | `variants.lower` closure is conditional on a trusted build of openai/math (Lean v4.34.1, huge library, `enable_nanoda: false`); no independent rebuild exists | Plus the toolchain mismatch (§3.8) |
| G72 | gap | P1 gives indices = 1 only as λ → ∞; at fixed λ the pointwise window [r((λ+1)/2), λ] does not shrink; this is the exact quantitative form of the H1 gap | Refines G17, G48 |
| G73 | blindspot | #142 for a fixed candidate f is a Π₃ sentence (not finitely refutable; independence from ZFC not excluded); no prior note recorded the arithmetical complexity of the rungs | See §5.1 items 2–4 for errors in the accompanying text |
| G74 | issue | A GitHub Support request to purge cached old SHAs needs the owner's signed-in web session; text prepared in `opus-dossier/round3_GITHUB_SUPPORT_REQUEST.txt` (no API exists) | — |
| G75 | concern | Shared-machine contention: two parallel Mathlib-scale builds exhausted the commit limit (free virtual 5.8 GB of 71 GB) while other lanes were running. LeanAPAP failed with allocation errors. Builds now run sequentially with LEAN_NUM_THREADS=6. Multi-agent resource governance is a blindspot of the swarm design | — |
| G76 | issue | openai/math on Windows: the lakefile's compatibility patches fail under Git for Windows' system-wide `core.autocrlf=true` (CRLF-converted .patch files). The fix is repo-local `core.autocrlf=false` plus process-scoped GIT_CONFIG_*. Reproducibility of the OpenAI artifact is platform-sensitive | — |

### 6.4 `round2/SOURCE_AUDIT.md` findings (verbatim, with dedup)

| ID | Class | Finding (verbatim) | Dedup |
|---|---|---|---|
| R2-K01 | concern | Kıral Theorem 1.2 claims r₃(N) ≤ CN exp(−c(log N)^{1/6}) via an AI-generated proof that no human has verified | — |
| R2-K02 | gap | New-step audit (Lemma 3.2, Prop 5.1 Step 4, §6) found no error; black-box inputs from Raghavan v3 (Lemma 4.5, A.7, A.8, BS Lemma 7) not audited | ≈ G59 |
| R2-K03 | issue | Remark 4.7 cites "the published PDF supplied with this repository", but no repository is attached to the Zenodo record | Verified (V7) |
| R2-K04 | blindspot | If correct, the k=3 window's lower end is unchanged (still 1/6 for log G₃/loglog N); only the loglog factor goes, so FRONTIER statements about exponents need no change, only the "up to loglog" wording | — |
| R2-R01 | issue | Abstract states (log log N)^{−1}; Thm 1.4 states (log log N)^{−1/6}. Abstract is weaker and implied; downstream (MOR 2607.17746) cites the weaker form | = G57 |
| R2-R02 | bug | Thm 4.9 (citing Schoen–Sisask Thm 5.1) as printed ("X ⊆ S", µ_X^{(k)}) admits a trivial counterexample; correct form is T ⊆ S with almost periods kT−kT | ⊂ G58 |
| R2-R03 | error | Lemma 4.4 proof applies Lemma 4.3 (needs f̂ ≥ 0) to u∗u instead of u◦u | ⊂ G58 |
| R2-R04 | issue | Notation O(L(σ)) with σ > 1 is ill-typed under L(x)=log(2/x); intended O(1+log σ) | ⊂ G58 |
| R2-R05 | gap | No explicit exponent constant c; only the technical Bohr constant c = 1/(2¹³·100) is explicit | — |
| R2-P01 | concern | Pollard–Codex claims log₂I_k(n) = (1+o(1))r_k(n) on a log-density-one set for every k ≥ 3, via AI-generated proof without independent review | — |
| R2-P02 | gap | Container input (Campos–Samotij Thm A "cheap cover" form) and the uniform first stage from MOR Thm 5.4 proof not checked against sources | — |
| R2-P03 | concern | MOR §7 report a natural obstacle for k=3 at r₃ = n exp(−√log n) (α = 1/2). Pollard's route avoids MOR's supersaturation hypothesis (9) by needing only α < 1 (polylog n/m ratio + two-stage containers). Not a contradiction, but the precise point where Pollard escapes the obstacle needs expert confirmation | — |
| R2-P04 | gap | **Bridge to #142** [D]: if r_k(N) = N exp(−(c+o(1))(log N)^β) with β<1 (any #142-type asymptotic with regularly varying defect), then log ρ(n/(log n)^{20k}) − log ρ(n) → 0, so Pollard's stated sufficient condition holds and Cameron–Erdős would follow at **all** n. Conversely, the exceptional shells are exactly sparse jumps of the dyadic defect f(s) = G_k(2^s) | = G62 |
| R2-P05 | blindspot | The density-one result uses only the Behrend–Rankin lower bound and subadditivity r(2N) ≤ 2r(N). It carries no information on the size of r_k, so it is not evidence for or against any #142 formula | — |
| R2-P06 | issue | Author metadata mismatch: Diderot/PDF "Jordan Pollard and OpenAI Codex" vs linked .tex `\author{OpenAI Codex with collaborating AI agents}` | — |
| R2-P07 | issue | MOR (July 2026) cite Raghavan's bound in the weaker abstract form (log log n)^{−1} | ⊂ G57 |
| R2-B01 | hole | BLS's restriction to infinitely many n is caused by Lemma 3.2 (smoothness C·r(n)/n ≥ r(M(n))/M(n) along a sequence), proven by contradiction with Behrend | Closes G44 |
| R2-B02 | gap | MOR Thm 1.4 removes the restriction for 2^{O(r_k)} (all n, k ≥ 3); sharp exponent still sequence-only (k ≥ 5), and Pollard–Codex's density-one extension is unreviewed | — |
| R2-L01 | gap | No kernel-checked quasipolynomial upper bound on r₃(N) exists in LeanAPAP (integer `int` is `sorry`) or in the Mathlib dirs checked; Mathlib has only qualitative Roth and Behrend's N·exp(−4√log N) | = G61 |
| R2-L02 | issue | LeanAPAP README promises exponent 1/9 for the integer case; the Lean statement targets 1/12 | = G60 (one-sided; §5.1 item 12) |
| R2-L03 | blindspot | `ff` (finrank ≤ 2¹⁴⁸·𝓛(dens A)⁹) has no local `sorry`, but imports a file with 14 `sorry` dummy positivity lemmas; axiom status unknown without `#print axioms ff` | Build re-queued (ROUND3 §7) |

### 6.5 "Unclaimed", "owed" and "could not verify" lists (verbatim, deduplicated)

- **Unclaimed (ROUND2 §6):** "an AP-specific superadditivity inequality (G50), identifying O6's index, a heuristic model predicting β₃ (round-1 G42), and the reverse portal G62."
- **Owed (DOSSIER §12):** "A sovereign zero-Mathlib port plus six-kernel replay is owed before any release." (See also G54 and "Single-kernel only: six-kernel replay was not done.")
- **Owed (DOSSIER §4):** "a novelty search is still owed, see ledger G38."
- **Could not fetch or verify (SOURCE_AUDIT §6):**
  - "I did not check the theorem text of Campos–Samotij arXiv:2408.06617 Theorem A (abstract only), nor MOR's eq. (22) / Theorem 5.4 proof in detail. Both are inputs to Pollard–Codex."
  - "I did not check the internal proofs of Raghavan Lemma 4.5, A.7 or A.8, of Bloom–Sisask Lemma 7, or of Schoen–Sisask Thm 5.1 (black boxes for both Raghavan and Kıral)."
  - "I did not build LeanAPAP, so there is no `#print axioms` output."
  - "I did not search the LeanAPAP blueprint PDF or the 'Paper' link on the homepage."
  - "I did not check the arXiv date of Bloom–Sisask 2309.02353v1."
- **Pending (ROUND3 §7):** the trusted build of openai/math `3344da59` (TRUSTED_BUILD_PLACEHOLDER), and the LeanAPAP `ff` axioms (APAP_PLACEHOLDER).

### 6.6 Open questions, as posed by the corpus (deduplicated)

1. H1: does r_k(2N)/r_k(N) → 2 (regular variation of index 1)? Equivalently, is there an AP-specific fixed-ratio superadditivity r(λN) ≥ (λ − o(1))r(N) (G17, G48, G50, G65, G72)?
2. H2/L3: does β₃ exist, and where in [1/6, 1/2] does it lie (G13, G14)? Is there any heuristic model that predicts it (G42, G66)?
3. Erdős's ratio question: does r_k/r_{k+1} → 0 for some named k ≥ 3? Which j ∈ [3, 64] is the O6 index (G51)? Can r₃/r₄ → 0 be reached at all, given the shape barrier (G20, G21)?
4. H5: a precise negative form of #142 ("r_k is not asymptotic to any function in class 𝒞"); and is a periodic factor P(√log N) acceptable (G18, G19)?
5. Kelley–Meka-type bounds with explicit exponents for k ≥ 4 (G15, G16).
6. Natural-density versions of O1/O1′, using the AP structure beyond the elementary class (G32, G49).
7. Is any 4-AP-free construction strictly better than the 3-AP ones (G22)? Eventual monotonicity of r_k(N)/N along an explicit sequence (G33)? The interaction with #201, R₃/G₃ → 1 (G34)? Uniformity in k, and the regime k = k(N) (G27)?
8. Can Kıral's spectral split be iterated to lower 1/β₃ below 6 (G67)? Does Kıral survive expert review (R2-K01, R2-K02, G59)?
9. Do Pollard–Codex's inputs hold (Campos–Samotij Thm A form; MOR Thm 5.4), and how does it escape MOR's k = 3 obstacle (R2-P02, R2-P03)?
10. Formal: does openai/math's `manuscriptQuantitativeDensityTheorem` build sorry-free with standard axioms (G71, pending)? Does LeanAPAP `ff` depend on `sorryAx` (R2-L03, pending)? Will the ratio variant and the rename be accepted upstream (#8740)?
11. Independence: could some rung (Π₃ or higher) be independent of ZFC (G73)?

---

## 7. Process and meta observations

### Coordination protocol (described in the corpus; treated as data)

- **Evidence labels:** [K] [X] [N] [P] [L] [C] [R] [D].
- **R7 classes:** hole, bug, issue, conflict, gap, concern, blindspot, dilemma, problem, error, derived-gap.
- **Status lines:** "0/1 problems retired", "REDUCTION_ONLY — open parent problem remains OPEN".
- **Claim IDs:** OPUS142-O/F/G; FO-prefixed ids in `seats/opus-report.md`, because the `F` prefix is shared by Fable 5.2 and Opus 5.5 (G55).
- **Dedup rule:** keep the strongest evidence label.
- **Red-flag list:** given for checking other agents' output.
- **Lane map:**
  - Codex: δ certificates and half-extension.
  - MiniMax / OpenCode: cyclic caps.
  - Neon 4: lattice gas, Lee–Yang, games.
  - GLM: synthesis and FINDINGS.
  - Astra, Grok: other seats, seen in the git log.
- The lane reads, and depends on, other lanes' files (ATLAS, FRONTIER, FINDINGS, SCALE_COMPARISON, RESEARCH_ROUTES, the Codex certificates), and it re-ran Codex scripts.

### Delegation

- The source audit was done by an AI subagent; the bridge was drafted by an AI subagent and rebuilt by the lane.
- Subagent output enters the dossier with the lane's labels, but SOURCE_AUDIT's single-reader checks ([D]) are not independent human verification.
- The audit says so itself.

### Velocity and moving targets

- The whole corpus was produced in about 3 hours.
- `DOSSIER_ROUND3.md` changed three times after the manifest was written, two of those during this read.
- The manifest is stale.
- Other agents committed to the same repo in parallel (`0bdf2c9`, `65ef245`, `830c244`).
- Reconcilers should pin to file hashes (§1.1).

### Public-repo actions (consequential, done under the owner's blanket "do all recommendations")

1. **A public git history rewrite** (`git filter-repo`) of a shared multi-agent repo, with a `--force-with-lease` push and a soft reset of the shared working copy while other lanes were active.
   - The purged commits (for example the one adding the arXiv PDFs) are still present in the local object store through the reflog (`d29c37c`, `dbc8d68`, …; reachable from no ref).
   - They can also persist in GitHub's cache and in other clones (G64).
2. **An erratum e-mailed to a third-party author**, from the user's personal address and under the user's name. Its content is mostly correct (§5.1 item 10). It is irreversible.
3. **An upstream GitHub issue (#8740)** filed from the user's account, with AI assistance disclosed. It is open and has no maintainer response yet.
4. **A GitHub Support request prepared** for the owner to submit (G74).
5. **Copyright:** the lane first committed third-party PDFs, including arXiv non-exclusive-licence files, to a public repo, then purged them and added `.gitignore`.

### Privacy (identifiers are not reproduced here)

- `DOSSIER.md` L3 has the user's full name, city and state, ORCID and lab handle, in a public, pushed file.
- `DOSSIER_ROUND3.md` L10 has the user's e-mail address, a Gmail message ID, and a **third-party paper author's e-mail address**, in a public, pushed file.
- `round3_GITHUB_SUPPORT_REQUEST.txt` names the user's account.
- Commit metadata carries the user's e-mail.
- SOURCE_AUDIT also copies a third party's ORCID from Zenodo metadata.
- The user may intend the author-of-record line. Publishing a third party's e-mail address and the message ID is a privacy concern worth raising with the user.

### Safety and governance

- G75 reports resource contention on the shared machine: concurrent Mathlib-scale builds by several agents caused out-of-memory failures.
- The lane is now running heavy builds (openai/math, LeanAPAP) on the shared machine. That is operationally risky for the other agents, and the lane itself calls it a "blindspot of the swarm design".
- No credentials, keys or tokens appear in the corpus.

### Epistemic hygiene (positive)

- Labels are applied consistently.
- Self-corrections are logged (G36, G47, G68).
- Statements about AI provenance are explicit, both for the lane and for the external preprints (Kıral, Pollard–Codex, OpenAI).
- The lane separates paper claims from Lean-verified claims (F6), which is exactly the failure mode it warns other agents about.

### Tooling notes from this read

- Firecrawl was out of credits; I used WebFetch.
- `erdosproblems.com` returned HTTP 403 to automated fetches, so its page-level details (comments, "working on" counts, last-edit date, quoted remark) remain unverified.
