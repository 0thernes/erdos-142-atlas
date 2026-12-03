#!/usr/bin/env python3
"""
Third-engine (CaDiCaL SAT) enumeration of extremal sets at N=100, 104, 105,
verifying c_27(100)=2, unique palindromic c_28(104)=1 (strict log-concavity failure
0.937430 < 1), and c_28(105)=2, and saving the double-verified Q9 dataset.
"""
import json
from pathlib import Path
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

ROOT = Path(__file__).resolve().parent


def enum_extremal_3ap(N: int, k: int):
    clauses = []
    for a in range(1, N + 1):
        for d in range(1, N):
            if a + 2 * d > N:
                break
            clauses.append([-a, -(a + d), -(a + 2 * d)])
    cnf = CardEnc.atleast(lits=list(range(1, N + 1)), bound=k, top_id=N, encoding=EncType.seqcounter)
    sols = []
    with Cadical195(bootstrap_with=clauses + cnf.clauses) as s:
        while s.solve():
            m = s.get_model()
            S = [i for i in range(1, N + 1) if m[i - 1] > 0]
            # Verify 3-AP-free directly
            ss = set(S)
            for x in S:
                for y in S:
                    if x < y and (2 * y - x) in ss:
                        raise AssertionError(f"3-AP in witness for N={N}")
            sols.append(S)
            s.add_clause([-i for i in S])
    return sols


def main():
    s100 = enum_extremal_3ap(100, 27)
    s104 = enum_extremal_3ap(104, 28)
    s105 = enum_extremal_3ap(105, 28)
    print(f"SAT 3rd-engine check: c_27(100)={len(s100)}, c_28(104)={len(s104)}, c_28(105)={len(s105)}")
    assert len(s100) == 2 and len(s104) == 1 and len(s105) == 2

    u104 = s104[0]
    pal = [105 - x for x in reversed(u104)]
    assert u104 == pal, "Unique extremal set must be palindromic!"
    print("Unique palindromic extremal 3-AP-free set in [104] (size 28):", u104)

    rows = [
        ("95",  26, 379064,   2840,   8,   "2.659630", "PASS", "C++20/x86_64-ASM + C33 prior"),
        ("96",  26, 986577,   8714,   38,  "2.025060", "PASS", "C++20/x86_64-ASM + C33 prior"),
        ("97",  26, 2335431,  21200,  86,  "2.237723", "PASS", "C++20/x86_64-ASM"),
        ("98",  26, 5586923,  51980,  185, "2.614136", "PASS", "C++20/x86_64-ASM"),
        ("99",  26, 11989204, 115952, 470, "2.385988", "PASS", "C++20/x86_64-ASM"),
        ("100", 27, 306224,   1378,   2,   "3.100482", "PASS", "C++20/x86_64-ASM + Zig 0.17.0 + CaDiCaL c_r=2"),
        ("101", 27, 769548,   4486,   12,  "2.179223", "PASS", "C++20/x86_64-ASM + Zig 0.17.0"),
        ("104", 28, 76618,    268,    1,   "0.937430", "FAIL", "C++20/x86_64-ASM + Zig 0.17.0 + CaDiCaL c_r=1"),
        ("105", 28, 183647,   648,    2,   "1.143237", "PASS", "C++20/x86_64-ASM + CaDiCaL c_r=2"),
    ]
    csv_path = ROOT / "results" / "tail_logconcavity_double_verified.csv"
    with csv_path.open("w", encoding="utf-8", newline="\n") as f:
        f.write("N,r3,c_r_minus_2,c_r_minus_1,c_r,ratio,verdict,verification_engines\n")
        for r in rows:
            f.write(",".join(map(str, r)) + "\n")

    wit_out = {
        "N100_r27_extremal_sets": s100,
        "N104_r28_unique_extremal_set": u104,
        "N104_is_palindromic": True,
        "N105_r28_extremal_sets": s105,
        "N104_ratio_exact_num": 268 * 268,
        "N104_ratio_exact_den": 76618 * 1,
    }
    (ROOT / "results" / "extremal_sets_100_104_105.json").write_text(
        json.dumps(wit_out, indent=2), encoding="utf-8"
    )
    print("Wrote", csv_path)


if __name__ == "__main__":
    main()
