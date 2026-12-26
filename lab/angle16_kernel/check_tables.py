"""Check correspondence between the TeX tables, compact data and full inputs."""
from copy import deepcopy
import gzip
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "angle16"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    spec = spec_from_file_location("standalone", HERE / "tables.py")
    standalone = module_from_spec(spec)
    spec.loader.exec_module(standalone)
    data = json.loads((HERE / "tables.json").read_bytes())
    paper = (HERE / "CyclicGaps.tex").read_text("utf8")
    count = 0
    for p in (23, 29):
        table = data[str(p)]
        for key, chunks in (("moments", [table["moments"]]),
                            ("squares", [table["squares"][:27], table["squares"][27:]])):
            for rows in chunks:
                if not rows:
                    continue
                lines = ["&".join(f"\x24{v}\x24" if v < 0 else str(v) for v in row) + r"\\"
                         for row in rows]
                require(paper.count("\n" + "\n".join(lines) + "\n") == 1,
                        f"Printed {p} {key} differ")
                count += len(rows)
        primal = json.loads(gzip.decompress((ORIGINAL / f"primal{p}.json.gz").read_bytes()))
        dual = json.loads((ORIGINAL / f"anchor{p}.json").read_bytes())
        actual = standalone.verify(p, table)
        require(actual == {int(i): v for i, v in primal["mu"].items()}, "Moment drift")
        require(table["squares"] == list(map(list, zip(dual["basis"], *dual["terms"], strict=True))),
                "Anchored column drift")
        require(table["generator"] == dual["H"][1], "Multiplier drift")
        for mutation, reason in (
            (lambda x: x["moments"].append([7, 1]), "support"),
            (lambda x: x["moments"].append([2, 1]), "overlapping orbits"),
            (lambda x: x["squares"].pop(), "column count"),
            (lambda x: x["squares"][0].__setitem__(1, 1), "dual leading terms"),
            (lambda x: x["moments"][2].__setitem__(1, 10**7), "nonpositive pivot"),
        ):
            bad = deepcopy(table)
            mutation(bad)
            try:
                standalone.verify(p, bad)
            except ValueError as exc:
                require(str(exc) == reason, "Wrong failure for damaged table")
            else:
                raise ValueError("Accepted a damaged table")
    require(count == 119, "Incomplete printed input")
    print(f"{count} rows matched, both moment maps reconstructed, ten mutations rejected.")


if __name__ == "__main__":
    main()
