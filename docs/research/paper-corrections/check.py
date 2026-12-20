"""Offline replay for the P1 and P3 correction. See README.md for the historical inputs."""
from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
SUITE = "papers/suite/"
EDITION = "2011171bf2f4a09557d31538500459999933569a"
REVIEW = "3a25d2384a19d65ab5dbe3529eab4574aba89cd1"
P1 = "E142-P1-Main-White-Paper"
P3 = "E142-P3-Navigator"
ARCHIVE = {
    P1 + ".md": "8c9c44474756fd632d21767098f19960cff965046aa922057ec5cf01f3439632",
    P1 + ".pdf": "332f145a6a505ec235c5446896ef558bafa54d9bce8215efd4259fd289413679",
    P3 + ".md": "663af1e7d7c7bbde1c1804b85991b2879f9f02292fc1eb660f1c231843ac804a",
    P3 + ".pdf": "1637d393649b40a2afd0f59d324ebc42668415df76523fe9d6808a433c6bf933",
    "p1/src/00_front.md": "bd4332bc8ecde1148a9b8c47779959f599b2f537e86a3116edba011c7a602abd",
    "p1/src/07_novelty.md": "7429be2b1f6754629742cf0dfd7e57ba5f4c694c37e874d24181190190b11740",
    "p1/src/08_errata.md": "a1ac6d8268a7e6841e8579f03ca0cc8b7eb825487cfaaba3033b8f74a1f0844a",
    "p3/src/01_summary.md": "7242e3f6152b2e16705f3a5bff206137098fdd4211574a4374c6c397fc828129",
}
# Raff and Zeilberger, arXiv:0907.2831v2 p. 2, columns k = 3, 4, 5, 6.
PRINTED = (17, 8, 5, 5)
U15 = (64, 34, 24, 10)
PAPERS = (84, 34, 24, 10)
ADDENDUM = (84, 34, 24, 11)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def check_sources(repo: Path, history: bool) -> None:
    def read(commit: str, path: str) -> bytes:
        if history:
            return subprocess.check_output(["git", "cat-file", "blob", f"{commit}:{path}"], cwd=repo)
        return (repo / path).read_bytes()

    documents = {}
    for name, digest in ARCHIVE.items():
        data = read(EDITION, SUITE + name)
        require(hashlib.sha256(data).hexdigest() == digest, f"v0.24.0 SHA-256 mismatch for {name}")
        if name.endswith(".md"):
            documents[name] = data.decode("utf-8").splitlines()
    for name, line, token in [
        (P1 + ".md", 18, "118 exact bounded-difference"),
        (P1 + ".md", 43, "8,5,4"),
        (P1 + ".md", 1704, "117 additional exact"),
        (P1 + ".md", 1857, "98 additional exact"),
        (P1 + ".md", 1867, "U-20"),
        (P1 + ".md", 1867, "`98`$ additional exact entries"),
        (P1 + ".md", 1867, "`118`$ additional exact entries"),
        (P3 + ".md", 58, "118 additional exact"),
    ]:
        require(token in documents[name][line - 1], f"Review the reference to {name} line {line}")

    addendum = read(REVIEW, SUITE + "FRONTIER-ADDENDUM.md").decode("utf-8")
    rows = re.findall(r"^\| ([3-6]) \| (\d+) \| (\d+) \| (\d+) \|", addendum, re.M)
    expected = [(k, p, d, d - p) for k, (p, d) in enumerate(zip(PRINTED, ADDENDUM), 3)]
    require([tuple(map(int, row)) for row in rows] == expected, "Review the four cutoff rows")
    require(r"\beta_6(11)=58/89" in addendum, "Missing six-term cutoff 11 entry")
    theorem = read(REVIEW, "lean/RothEscapeCascade.lean").decode("utf-8")
    signature = theorem.split("theorem cyclic6_ceiling_all_ge_8\n", 1)[1].split(":= by", 1)[0]
    for fragment in ["BoundedAPFree 6 10 S", "3 * countPrefix S n ≤ 2 * n + 14",
                     "8 ≤ P", "BoundedAPFree 6 (P - 1) (perBit P mask 0)",
                     "3 * maskWeight P mask ≤ 2 * P"]:
        require(fragment in signature, f"Review the ceiling theorem at {fragment}")
    print(f"Verified {len(ARCHIVE)} v0.24.0 hashes, Markdown lines, addendum rows and signature fragments")


def additions(limits: tuple[int, ...]) -> set[tuple[int, int]]:
    return {(k, d) for k, (p, end) in enumerate(zip(PRINTED, limits, strict=True), 3)
            for d in range(p + 1, end + 1)}


def check_table() -> None:
    tex = (HERE / "Correction.tex").read_text(encoding="utf-8")
    rows = re.findall(r"& (\d+) & (\d+) & (\d+) & (\d+) & (---|\d+)\\\\", tex)
    expected = [(*PRINTED, "---"), (*U15, "97"), (*PAPERS, "117"), (*ADDENDUM, "118")]
    require([(*map(int, row[:4]), row[4]) for row in rows] == expected, "LaTeX table mismatch")
    for *limits, total in expected[1:]:
        pairs = additions(tuple(limits))
        require(len(pairs) == int(total) and (6, 5) not in pairs, f"Wrong count at {limits}")
    require(additions(ADDENDUM) - additions(PAPERS) == {(6, 11)}, "Wrong new pair")
    print("Additional (k,D) pairs: 97, 117, 118. The last increment is (6,11).")


def check_periods() -> None:
    chosen = {1, 2, 3, 5, 6, 7}
    for p, expected in [(8, (4, 6)), (9, (5, 7)), (10, (5, 8))]:
        edges = {frozenset((a + i * d) % p for i in range(6))
                 for a in range(p) for d in range(1, p)}
        distinct = {e for e in edges if len(e) == 6}
        if p == 8:
            require(3 * len(chosen) > 2 * p and all(not e <= chosen for e in distinct),
                    "Invalid period-eight counterexample")
            require(frozenset({1, 5}) in edges and {1, 5} <= chosen, "Missing step-four violation")
        caps = []
        for family in (edges, distinct):
            masks = [sum(1 << a for a in e) for e in family]
            caps.append(max(s.bit_count() for s in range(1 << p) if all(s & m != m for m in masks)))
        require(tuple(caps) == expected, f"Period {p} mismatch: {caps}")
        print(f"P={p}, nonzero-step maximum {caps[0]}, six-distinct maximum {caps[1]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[2], help="Atlas root")
    parser.add_argument("--history", action="store_true", help="Read the two recorded Git revisions")
    args = parser.parse_args()
    check_sources(args.repo, args.history)
    check_table()
    check_periods()
