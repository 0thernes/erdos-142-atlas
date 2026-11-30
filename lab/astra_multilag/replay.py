"""Check three exact circulations for the lag-marker relaxation using integers."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LAB = HERE.parent
WORDS = (
    "000000000000011011000011011",
    "100110000001010000001",
    "0100101000001000110001000001",
)
ALTERNATE_27 = "000000000000101101000101101"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def statistics(word):
    bits = tuple(map(int, word))
    n = len(bits)
    ones = sum(bits)
    triples = [sum(bit * bits[(i+d) % n] * bits[(i+2*d) % n]
                   for i, bit in enumerate(bits)) for d in range(1, 28)]
    births = [sum(bit * (1-bits[(i-d) % n])
                  for i, bit in enumerate(bits)) for d in range(1, 28)]
    # Localized constraint valid when step 27 is forbidden, using context b_(i-1).
    local = sum(bits[(i-1) % n]*bit*(1-bits[(i-27) % n]-bits[(i+27) % n])
                for i, bit in enumerate(bits))
    return {"period": n, "ones": ones, "triples": triples, "births": births,
            "surpluses": [2*m-ones for m in births], "adjacent_context_slack": local}


def lf_hash(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def mixture(stats, counts):
    n = sum(c*s["period"] for c, s in zip(counts, stats))
    ones = sum(c*s["ones"] for c, s in zip(counts, stats))
    surplus = [sum(c*s["surpluses"][i] for c, s in zip(counts, stats)) for i in range(27)]
    local = sum(c*s["adjacent_context_slack"] for c, s in zip(counts, stats))
    return {"multiplicities": counts, "length": n, "ones": ones, "density": str(Fraction(ones,n)),
            "surpluses_by_lag_1_to_27": surplus, "negative_lags": [i+1 for i,v in enumerate(surplus) if v < 0],
            "tight_lags": [i+1 for i,v in enumerate(surplus) if v == 0], "adjacent_context_slack": local}


def check_periodic_approximation(counts, mix, k):
    # At each join, a zero buffer preserves legal triples and can only create extra births.
    word = "".join(w*(c*k)+"0"*38 for w,c in zip(WORDS, counts) if c)
    stats = statistics(word)
    require(all(x == 0 for x in stats["triples"][:19]), "buffered word violates the base shift")
    require(stats["period"] == mix["length"]*k + 38*sum(c>0 for c in counts)
            and stats["ones"] == k*mix["ones"], "incorrect buffered density")
    require(all(v >= k*t for v,t in zip(stats["surpluses"], mix["surpluses_by_lag_1_to_27"])),
            "buffer decreased a marker surplus")


def verify():
    p27_file = LAB / "astra_step27" / "result.json"
    phase_file = LAB / "astra_phase_breaks" / "result.json"
    p27 = json.loads(p27_file.read_text(encoding="utf-8"))
    phase = json.loads(phase_file.read_text(encoding="utf-8"))
    require(WORDS[0] in p27["maximizing_necklaces"], "period-27 source mismatch")
    require([WORDS[1], WORDS[2]] == [phase["obstructions"][m]["word"] for m in ("single","paired")],
            "period-21 or period-28 source mismatch")
    for name in ("single","paired"):
        cert = phase["certificates"][name]
        require(cert["edges_checked"] == 19_925_242 and cert["minimum_residual"] == 0,
                "upstream upper certificate metadata mismatch")
    stats = [statistics(word) for word in WORDS]
    require(all(not any(s["triples"][:19]) for s in stats), "input orbit has forbidden progression")
    require([s["period"] for s in stats] == [27,21,28], "wrong witness periods")
    mixes = [mixture(stats, c) for c in ([1,0,0], [3,4,0], [3,3,1])]
    require([m["density"] for m in mixes] == ["8/27",phase["cutoff_27_upper_single"],
                                              phase["cutoff_27_upper_paired"]], "upper/lower mismatch")
    require([m["negative_lags"] for m in mixes] == [[27],[21],[]], "unexpected feasibility")
    require(mixes[-1]["tight_lags"] == [21,27], "sharp multipliers may have further support")
    require(mixes[-1]["adjacent_context_slack"] == -6, "localized separation mismatch")
    require(ALTERNATE_27 in p27["maximizing_necklaces"], "alternate word source mismatch")
    alternate = mixture([statistics(ALTERNATE_27), *stats[1:]], [3,3,1])
    require(alternate["density"] == "25/86" and not alternate["negative_lags"]
            and alternate["tight_lags"] == [21,27] and alternate["adjacent_context_slack"] == 0,
            "alternate nearest-neighbor circulation failed")
    # Solve the equality conditions on the first two orbits by Cramer's rule.
    density = Fraction(mixes[-1]["density"])
    rows = [[s["surpluses"][20], s["surpluses"][26], density*s["period"]-s["ones"]] for s in stats]
    (u,v,w), (x,y,z) = rows[:2]
    determinant = u*y-v*x
    require(determinant != 0, "the active prices would not be unique")
    prices = [(w*y-v*z)/determinant, (u*z-w*x)/determinant]
    require(prices == [Fraction(1,344),Fraction(7,344)], "normalized prices disagree")
    require(all(i*prices[0]+j*prices[1] == k for i,j,k in rows), "orbit inequality not tight")
    for mix in mixes:
        for k in (1,2,5):
            check_periodic_approximation(mix["multiplicities"], mix, k)
    return {"source_sha256_lf": {str(p.relative_to(LAB).as_posix()): lf_hash(p) for p in (p27_file, phase_file)},
            "lag_order": list(range(1,28)), "words": [dict(word=w, **s) for w,s in zip(WORDS,stats)],
            "cases": dict(zip(("without_27","with_27_without_21","with_21_and_27"), mixes)),
            "alternative_period_27_word": ALTERNATE_27, "alternative_circulation": alternate,
            "sharp_prices_for_21_and_27": list(map(str, prices)), "tight_orbit_determinant": determinant}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the JSON record")
    args = parser.parse_args()
    result = verify()
    path = HERE / "result.json"
    if args.write:
        path.write_bytes((json.dumps(result, indent=2)+"\n").encode("ascii"))
    else:
        require(result == json.loads(path.read_text(encoding="ascii")), "result record differs")
    print("Exact optima for the three lag-subset cases: 8/27, 16/55, 25/86")
    print("Sharp normalized multipliers at lags 21,27: 1/344, 7/344")
    print("Full-circulation adjacent-context slack: -6; result SHA-256 (LF):", lf_hash(path))
