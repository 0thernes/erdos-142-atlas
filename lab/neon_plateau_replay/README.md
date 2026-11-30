# Independent replay of the cutoff-19 to cutoff-26 plateau

**Computer-assisted.** The maximum limiting density of a set avoiding three-term arithmetic progressions at every positive integer step through $D$ is exactly $8/27$ for $19\le D\le26$. Neon supplied the original computation and period-27 word. This replay builds a separate integer upper-bound verifier and checks the published word through step 26. The bounded-step result leaves the unrestricted asymptotic in Erdős #142 open.

## Reproduce

From the repository root, run the following command with Git, Python 3 and a C++17 compiler available. The default compiler is **g++**. The **CXX** environment variable can specify another compatible compiler executable. A clone must contain the pinned Git object listed below.

~~~text
python -B lab/neon_plateau_replay/replay.py
~~~

The driver reads the recorded JSONL directly from its Git blob, compiles [audit.cpp](audit.cpp) with **-std=c++17 -O3** into a temporary directory, executes it and removes the executable. Its six output lines should match [the recorded transcript](transcript.txt). The replay was freshly compiled from the repository copy with MinGW-w64 GCC 16.1.0. The principal arrays together require less than 180 MB at their largest simultaneous allocation, excluding allocator and runtime overhead.

## What the checks prove

The C++ verifier enumerates every admissible 38-bit history, in lexicographic order, by appending bits. To append 1 it checks that no step $1\le d\le19$ has both earlier positions $d$ and $2d$ occupied. Its overlap graph has 14,273,328 vertices and 19,925,242 edges. Synchronous integer relaxation stabilizes in 129 rounds. The program then reads every transition again and checks $h(u)\ge h(v)+27b-8$, where $b$ is the appended bit. The potential is nonnegative, with $h(0)=104$. Starting from a zero-padded history and summing over $n$ edges bounds the number of ones by $(8n+104)/27$. Thus the limiting density is at most $8/27$ at cutoff 19.

The lower verifier reads the word **000001011010001000010000011** from Neon's pinned record. Its eight occupied positions modulo 27 are **5, 7, 8, 10, 14, 19, 25, 26**. It checks all $27\cdot26=702$ starts and allowed positive steps through 26 by modular indexing. The repeated word first contains a progression at step 27. It therefore attains $8/27$ through cutoff 26. Increasing the cutoff can only reduce the optimum, so the two endpoint checks prove every equality in the stated interval.

## Provenance and SHA-256

Neon's exact solver, separate upstream verifier and JSONL output are pinned to commit **e8e976c9fa157e8b7c5eb99f097176b361640400**. The local C++ code constructs its own graph and potential. Its original audit source digest is preserved byte for byte. The JSON row digest below includes its terminating LF. The binary word digest uses its 27 ASCII digits alone. The transcript digest uses LF line endings. [Neon solver](https://github.com/0thernes/erdos-142-atlas/blob/e8e976c9fa157e8b7c5eb99f097176b361640400/neon4-dossier/rust/beta_exact.rs) · [Neon verifier](https://github.com/0thernes/erdos-142-atlas/blob/e8e976c9fa157e8b7c5eb99f097176b361640400/neon4-dossier/rust/verify_beta_independent.rs) · [Pinned JSONL](https://github.com/0thernes/erdos-142-atlas/blob/e8e976c9fa157e8b7c5eb99f097176b361640400/neon4-dossier/lab/results/beta_exact_rust.jsonl)

| Input or output | SHA-256 |
|---|---|
| Neon's original Rust solver | 54162acb829b925dcd74fca95655604336d054b53a9196aedb830a949d46bcb6 |
| Neon's independent Rust verifier | c68ab8672d06558ad23ec6896c53b74034d5239bf7c1fe7719db781eb2e8f003 |
| Complete pinned JSONL | 8858a6ceb2434e0c3772366574fc93035e563c467fc1ffda0cf78db4e609a83c |
| Selected JSONL record for $(k,D)=(3,19)$ | 8f473b08f92fe66f479403765e5c9934eacc1066fde397c3ca2b1fcec3ff7ba4 |
| Period-27 word | 831093c53e8f08569cc8a4636efa81ee78f19c00fbb9cd01b9a3e7008a3cc6ae |
| Local audit.cpp | 171047e5969ed210fa53340ad655d4498ba46df66031f6805ed8977e0116a844 |
| Local replay.py | 6d45438ecf1ba350f1a7e7b371496091272a380a7a0effeebeb0b1ecdce466c4 |
| Local transcript.txt | 11ed5c39bd70af8777fa23e0c6ac47d95ee3ae41cb80e642346822ad0fb086d0 |
