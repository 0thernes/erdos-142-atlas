"""Restore seats/CONFLICTS.tsv from HEAD and APPEND this seat's rows correctly.

The first attempt rewrote the file instead of appending and dropped the existing rows.
This restores from git and appends without touching existing content.
"""
from pathlib import Path
import subprocess

BASE = Path(r"Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142")
CP = BASE / "seats" / "CONFLICTS.tsv"

ROWS = [
    ("MCC01",
     "ATLAS.md sec 3.3: the exact value at D=19 is open",
     "BOUND_ZOO B052: beta_3(D) = 8/27 exactly for 19 <= D <= 26 (Neon4 Rust solver + independent Rust verifier + C++ replay)",
     "status/range", "open",
     "Not a contradiction in the mathematics: the canonical lab's own D=19 solve failed (lab/out/beta3_D19.json empty, lab/out/beta3_D19.err present) and the value comes from a different engine. Reword ATLAS sec 3.3 to say 'not computed by the canonical lab' rather than 'open'. Seat MC08."),
    ("MCC02",
     "concurrent dossier: arXiv 2402.17995 titled 'Quasipolynomial bounds on the inverse theorem for the Gowers U^{s+1}[N]-norm'",
     "arXiv record: 'Improved Bounds for Szemeredi's Theorem' (Leng, Sah, Sawhney); theorem stated for k >= 5",
     "value", "closed",
     "The bound was quoted correctly; the title and the k-range were wrong. Corrected in the COMB-039 white paper; every arXiv identifier cited there was re-fetched and checked against the arXiv record. Seat MC10."),
    ("MCC03",
     "O'Bryant's r_{k,D}(N) (arXiv:0811.3057): no k-term D-progression, i.e. no k values on a polynomial of degree <= D",
     "this dossier's bounded-difference quantity: no k-term arithmetic progression whose common difference is <= D",
     "convention", "open",
     "Same words, different objects; they coincide only at D = 1. Add a crosswalk row and reserve alpha_{k,D} for the difference-bounded quantity. Seat MC09."),
]


def main() -> None:
    head = subprocess.run(["git", "show", "HEAD:seats/CONFLICTS.tsv"], cwd=str(BASE),
                          capture_output=True, text=True, check=True).stdout
    lines = head.splitlines()
    header = lines[0]
    existing = [ln for ln in lines[1:] if ln.strip()]
    have = {ln.split("\t")[0] for ln in existing}
    add = ["\t".join(r) for r in ROWS if r[0] not in have]
    CP.write_text(header + "\n" + "\n".join(existing + add) + "\n", encoding="utf-8", newline="")
    print("restored %d existing rows, appended %d" % (len(existing), len(add)))


if __name__ == "__main__":
    main()
