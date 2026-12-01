# Native Lean replay of the four-term checkpoint certificate

**Evidence class:** computer-assisted. [ReplayBlocks.lean](ReplayBlocks.lean)
reads the AP4BLOCK bytes with Lean 4.35.0 and its standard library. It checks
the initial block and then starts at the recorded label of every checkpoint.
The first block runs for up to 112 occupied-site jumps. Repeating blocks run
for up to 13. A branch can end earlier when it has no legal continuation of
positive prefix score.

For a jump of length `g` and an arithmetic progression with step `e ≥ g`,
the three previous occupied sites must have ages `e-g`, `2e-g`, and `3e-g`.
The reader checks these ages directly. It retains the history in two words so
that ages 64 and 65 are available at cutoff 22. Each stored row supplies the
most recent 44 sites and a mask of gaps already forbidden by earlier triples.
That mask shifts with each jump. A new triple ending at a newly inserted site
uses two previous ages at most `2e-g ≤ 43`, so no omitted older occupied site
is needed to create a new prohibition. At a block end the reader reconstructs
the entire future prohibition mask and requires a matching checkpoint of at
least the incoming score. Exact key comparisons resolve hash collisions.

The condition `16(g-1) < score` is checked on every branch. The score cap
236 permits testing gap 15. The largest label in the file is 190, so the
reported peak of 236 requires a visit inside a block. The reader rejects both
an exceeded cap and a cap never reached.

## Measured replay

The original hash-slot edition took 118.774 seconds on Windows, including reading, indexing and checking the 18,081,236-byte payload. The canonical edition sorts rows by their two numeric masks. In a paired replay on the same Windows host, the canonical file took 137.217 seconds and the historical file took 137.428 seconds. The two readers ran concurrently. Both editions give the following output. Compilation and decompression precede a timed reader run. [Original and canonical SHA-256 digests, sorting comparison and XZ settings](README.md#canonical-encoding-and-the-historical-edition)

```text
VERIFIED D=22 p=16 q=39 max=236 checkpoints=1130075 checked=811806470 leaves=1654840
```

The counts refer to visits over the initial block and all repeating blocks.
A history can occur more than once. The Lean and C++ readers independently
produced the same three counts and peak on these bytes.

## Reproduction

Run from the repository root with the Lean toolchain named in
[`lean-toolchain`](../../lean/lean-toolchain). The commands use an ignored
build directory on the checkout's drive.

```text
python -c "from pathlib import Path; Path('.tmp/lean-block-replay').mkdir(parents=True, exist_ok=True)"
elan run leanprover/lean4:v4.35.0 lean -DwarningAsError=true -c .tmp/lean-block-replay/ReplayBlocks.c lab/cutoff22-future/ReplayBlocks.lean
elan run leanprover/lean4:v4.35.0 leanc -O3 -o .tmp/lean-block-replay/replay_blocks.exe .tmp/lean-block-replay/ReplayBlocks.c
python -c "import hashlib,lzma; from pathlib import Path; b=lzma.decompress(Path('lab/cutoff22-future/cutoff22.ap4.xz').read_bytes()); assert hashlib.sha256(b).hexdigest()=='afe1f3a6cca1d55493ca9779c49a936fcd42d1dde2b4768f38114c57af6922f6'; Path('.tmp/lean-block-replay/exact.ap4').write_bytes(b)"
elan run leanprover/lean4:v4.35.0 ./.tmp/lean-block-replay/replay_blocks.exe .tmp/lean-block-replay/exact.ap4
```

The eight corruptions and the positive four-visit example in
[`replay.py`](replay.py) also apply to this executable. An additional tiny
case isolates a peak occurring strictly inside a block. Encode the header
`struct.pack("<8s7I", b"AP4BLOCK", 1, 3, 4, 3, 1, cap, 0)` with no rows.
For caps 2, 3 and 4, the checker respectively rejects an excessive score,
accepts three visits with zero leaves, and rejects an unattained cap.

The kernel theorem
[`cutoff22_affine_of_blocks`](BlockInduction.lean) derives the all-length
affine inequality from semantic root and repeating-block hypotheses. This
executable supplies a separate native computation of those finite checks.
A proof term linking the decoded bytes to the theorem's hypotheses remains
open.
