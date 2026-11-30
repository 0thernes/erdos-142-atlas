"""Rebuild and verify the cutoff-27 contextual certificate, including its sharp scale."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import tempfile

from replay import HERE, LAB, lf_hash, require, statistics


GRAPH_SOURCE_SHA = "bbedd9888be7d9f6e706efcc092cb5a5c572394d9b67d9045a0b45450170ced6"
CYCLE = "0010110100010110000000000101100011010000000000110100010110100000000000001101100001101100000000000"


def localized(bits, lag):
    n = len(bits)
    direct = sum(bits[(i-1)%n]*b*(1-bits[(i-lag)%n]-bits[(i+lag)%n])
                 for i,b in enumerate(bits))
    causal = sum(b*(bits[(i-1)%n]*(1-bits[(i-lag)%n])
                    -bits[(i-lag)%n]*bits[(i-lag-1)%n]) for i,b in enumerate(bits))
    require(direct == causal, "forward and reindexed localized scores differ")
    return direct


def run(compiler):
    upstream, source = LAB/"astra_phase_breaks"/"phase.cpp", HERE/"local_test.cpp"
    require(lf_hash(upstream) == GRAPH_SOURCE_SHA, "cutoff-19 graph source changed")
    graph_header, split, _ = upstream.read_text(encoding="utf-8").partition("int main(int argc, char** argv)")
    require(bool(split), "could not find graph CLI boundary")
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp/"graph.hpp").write_text(graph_header,encoding="utf-8")
        binary = tmp / ("local.exe" if os.name == "nt" else "local")
        flags = ["-static"] if os.name == "nt" else []
        subprocess.run([compiler, "-O3", "-std=c++17", *flags, "-I", str(tmp), str(source),
                        "-o", str(binary)], check=True)
        out = subprocess.run([str(binary)], capture_output=True, encoding="ascii", check=True).stdout
    graph, cert = [line.split() for line in out.splitlines()]
    require(graph[:3] == ["graph","14273328","19925242"] and cert[0] == "certificate",
            "unexpected graph summary")
    rounds, vertices, edges, minimum, maximum = map(int, cert[1:])
    require((vertices,edges,minimum) == (14_273_328,19_925_242,0), "incomplete edge audit")
    s = statistics(CYCLE)
    require(not any(s["triples"][:19]), "the search obstruction violates the cutoff-19 shift")
    l21, l27 = (localized(tuple(map(int,CYCLE)), d) for d in (21,27))
    n, ones = s["period"], s["ones"]
    base = 168*ones-50*n+7*s["births"][26]+s["births"][20]
    delta = 12*n-695*s["surpluses"][20]-49*s["surpluses"][26]+2064*(l27+2*l21)
    scale = Fraction(delta,-base)
    require((scale,base,delta)==(7926,-2,15852), "wrong scale obstruction")
    estimate = Fraction(50*scale-12,172*scale)
    require(estimate == Fraction(384,1321), "density bound mismatch")
    return {"graph_cpp_sha256_lf": GRAPH_SOURCE_SHA, "local_cpp_sha256_lf": lf_hash(source),
            "vertices": vertices, "original_edges_checked": edges, "integer_weighted_sweeps": rounds,
            "minimum_residual": minimum, "maximum_potential": maximum,
            "sharp_scale_in_search_direction": int(scale), "density_bound": str(estimate),
            "improvement_over_25_86": str(Fraction(25,86)-estimate),
            "witness": {"word": CYCLE, "period": n,"ones": ones,
                        "births21":s["births"][20], "births27":s["births"][26],
                        "L21":l21,"L27":l27,"base":base,"correction":delta}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--write", action="store_true", help="replace the recorded result")
    args=parser.parse_args()
    result=run(args.compiler)
    record=HERE/"local_result.json"
    if args.write:
        record.write_bytes((json.dumps(result,indent=2)+"\n").encode("ascii"))
    else:
        require(result == json.loads(record.read_text(encoding="ascii")), "certificate record differs")
    print("All 19,925,242 integer edges passed. Contextual upper bound is 384/1321.")
    print("Local result SHA-256 (LF):",lf_hash(record))
