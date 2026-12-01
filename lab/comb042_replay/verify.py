"""Exact arithmetic for the COMB-042 finite walk; see README.md for conventions."""

import argparse
import hashlib
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path


CANTOR = (1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40)
SWAP = (1, 2, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40)
MIN_SECOND_MOMENT = (1, 2, 4, 5, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40)
DIRECTORY = Path(__file__).resolve().parent
SOURCE_JSON = DIRECTORY / "source_comb042.json"
SOURCE_SHA256 = "110067132e8ebec37039b66f91624822821ed129988e4323dda6f121e6a7a469"
SUPPORT_TABLE = DIRECTORY / "extremal_supports.tsv"
CONTROLS = {
    "none": (),
    "optimal_r3_40": CANTOR,
    "cantor": CANTOR,
    "random_apfree": (2, 3, 8, 16, 17, 20, 21, 27, 28),
    "random_apfree_2": (2, 3, 7, 15, 18, 19, 22, 24, 32, 38, 39),
    "block_control": tuple(range(20, 35)),
}


def ap_free_sets(target, chosen=(), candidates=tuple(range(1, 41))):
    """Generate increasing supports, excluding every possible third AP site."""
    if len(chosen) == target:
        yield chosen
        return
    while len(chosen) + len(candidates) >= target:
        site, *later = candidates
        candidates = later
        forbidden = {2 * site - earlier for earlier in chosen}
        compatible = [x for x in later if x not in forbidden]
        yield from ap_free_sets(target, chosen + (site,), compatible)


@dataclass(frozen=True)
class Result:
    participation: Fraction
    second_moment: Fraction
    return_prob: Fraction
    mass_within_5: Fraction
    norm: Fraction


def walk(defects, steps, half=60):
    """Propagate signed integer numerators with common amplitude denominator."""
    defects = set(defects)
    amplitudes = {0: (1, 1)}
    for _ in range(steps):
        shifted = {}
        for x, (coin0, coin1) in amplitudes.items():
            if x < half:
                shifted.setdefault(x + 1, [0, 0])[1] = coin0 + coin1
            if x > -half:
                sign = -1 if x in defects else 1
                shifted.setdefault(x - 1, [0, 0])[0] = sign * (coin0 - coin1)
        amplitudes = shifted
    denominator = 2 ** (steps + 1)
    mass = {x: a * a + b * b for x, (a, b) in amplitudes.items()}
    sum_fourth = sum(a**4 + b**4 for a, b in amplitudes.values())
    return Result(
        participation=Fraction(denominator**2, sum_fourth),
        second_moment=Fraction(sum(x * x * p for x, p in mass.items()), denominator),
        return_prob=Fraction(mass.get(0, 0), denominator),
        mass_within_5=Fraction(sum(p for x, p in mass.items() if abs(x) <= 5), denominator),
        norm=Fraction(sum(mass.values()), denominator),
    )


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact_table(results):
    columns = ["sites", "return_prob", "participation", "second_moment", "mass_within_5", "norm"]
    rows = ["\t".join(columns)]
    for sites, result in sorted(results.items()):
        cells = [",".join(map(str, sites))] + [str(getattr(result, field)) for field in columns[1:]]
        rows.append("\t".join(cells))
    return ("\n".join(rows) + "\n").encode("ascii")


def check_published(path, controls):
    data = sys.stdin.read() if path == Path("-") else path.read_text(encoding="utf-8-sig")
    rows = json.loads(data)["runs"]
    require(len(rows) == 6 and {r["name"] for r in rows} == set(CONTROLS), "control names")
    fields = {"ipr": "participation", "spread": "second_moment", "return_prob": "return_prob",
              "mass_within_5": "mass_within_5", "norm": "norm"}
    for row in rows:
        name = row["name"]
        require(tuple(row["defects"]) == CONTROLS[name], f"{name} sites")
        require(row["size"] == len(CONTROLS[name]), f"{name} size")
        for steps in (20, 40, 80):
            for field, attribute in fields.items():
                actual = getattr(controls[name, steps], attribute)
                published = Fraction(str(row[f"t{steps}"][field]))
                require(abs(actual - published) <= Fraction(5, 10**9),
                        f"{name} t={steps} {field}: {actual} versus {published}")
    print("Pinned JSON matches all six supports and 90 rounded observables.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-json", type=Path, help="compare archived source rows from file or '-' for stdin")
    parser.add_argument("--write-table", action="store_true", help="regenerate the exact 20-support TSV")
    args = parser.parse_args()

    # Excluding a 16-set excludes every larger set by deletion.
    ternary_sites = {a + 3 * b + 9 * c + 27 * d for a, b, c, d in product((0, 1), repeat=4)}
    require(tuple(sorted(ternary_sites - {0})) == CANTOR, "ternary support identity")
    require(next(ap_free_sets(16), None) is None, "unexpected size-16 support")
    results = {sites: walk(sites, 40) for sites in ap_free_sets(15)}
    require(len(results) == 20 and SWAP in results and CANTOR in results, "maximum-set census")
    require(all(r.norm == 1 for r in results.values()), "40-step norm")
    for sites, result in results.items():
        nearby = [x for x in sites if x <= 20]
        require(walk(nearby, 40).return_prob == result.return_prob, "return light cone")
    cantor, swap = results[CANTOR], results[SWAP]
    require(cantor.return_prob == Fraction(61024094993, 137438953472), "Cantor return")
    require(cantor.participation == Fraction(9444732965739290427392, 1776238776027333992179),
            "Cantor participation")
    require(sum(r.return_prob >= cantor.return_prob for r in results.values()) == 1,
            "Cantor return rank")
    require(sum(r.participation < cantor.participation for r in results.values()) == 15 and
            sum(r.participation > cantor.participation for r in results.values()) == 4,
            "Cantor participation rank")
    require(swap.participation == min(r.participation for r in results.values()),
            "one-site swap minimum")
    require(cantor.second_moment == Fraction(1639363841935, 17179869184), "Cantor second moment")
    require(sum(r.second_moment < cantor.second_moment for r in results.values()) == 12 and
            sum(r.second_moment > cantor.second_moment for r in results.values()) == 7,
            "Cantor second-moment rank")
    minimum = Fraction(3131033330899, 34359738368)
    require(results[MIN_SECOND_MOMENT].second_moment == minimum and
            sum(r.second_moment <= minimum for r in results.values()) == 1,
            "unique minimum second moment")
    print("All 20 maximum 3-AP-free supports in [1,40], t=40")
    print("return prob.    participation    sites")
    for sites, result in sorted(results.items()):
        print(f"{float(result.return_prob):.10f}    {float(result.participation):.10f}    {sites}")
    print(f"Cantor exact return {cantor.return_prob}, exact participation {cantor.participation}")
    print(f"Cantor second moment {cantor.second_moment}, rank 13 of 20 in ascending order.")

    controls = {(name, t): walk(sites, t) for name, sites in CONTROLS.items() for t in (20, 40, 80)}
    print("Source controls: size, t=40 return and participation, t=80 retained mass")
    for name, sites in CONTROLS.items():
        early, late = controls[name, 40], controls[name, 80]
        require(early.norm == 1 and late.norm < 1, f"{name} boundary check")
        require(walk(sites, 80, half=80).norm == 1, f"{name} unrestricted 80-step norm")
        print(f"{name:16} {len(sites):2}  {float(early.return_prob):.8f}  "
              f"{float(early.participation):.8f}  {float(late.norm):.8f}")
    require(hashlib.sha256(SOURCE_JSON.read_bytes()).hexdigest() == SOURCE_SHA256, "pinned source JSON hash")
    check_published(SOURCE_JSON, controls)
    if args.source_json and args.source_json != SOURCE_JSON:
        check_published(args.source_json, controls)

    encoded = exact_table(results)
    if args.write_table:
        SUPPORT_TABLE.write_bytes(encoded)
    require(SUPPORT_TABLE.read_bytes() == encoded, "20-support TSV differs from the exact replay")
    print(f"Verified {SUPPORT_TABLE.name} (SHA-256 {hashlib.sha256(encoded).hexdigest()}).")


if __name__ == "__main__":
    main()
