"""Stress the actual C++ and Rust prefix filters against direct arithmetic.

Test the cross-cost predicate on every outsider at each sampled mask and
budget, then check all subsets of small candidate pools by an exact
independent-set recursion. This tests the pruning rules separately from
the full half-interval enumeration. Python 3.9+, C++20, stable Rust.
"""
from functools import lru_cache
import itertools
import os
from pathlib import Path
from random import Random
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
SEED = [int(format(i, "b"), 3) for i in range(32)]
RIGHT = {243 + x for x in SEED}
OUT = [x for x in range(182) if x not in SEED]

CPP = r"""
int main(){
    init();
    buildBounds();
    M keep;
    int n;
    while(cin >> keep >> k >> b >> n) {
        Set v;
        for(int i=0,x;i<n;i++){cin>>x;v.add(x);}
        filterCross(v,keep);
        bool ok = v.size()>k && canFit(keep,v,v.size()-k-1);
        cout << ok;
        while(v.size())cout << ' ' << v.pop();
        cout << '\n';
    }
}
"""
RS = r"""
fn main(){
    use std::io::{self,BufRead};
    let tab=Tables::build();
    for row in io::stdin().lock().lines() {
        let v=row.unwrap();
        let p:Vec<u32>=v.split_whitespace().map(|s|s.parse().unwrap()).collect();
        let mut pool=Bits182::default();
        assert_eq!(p[3] as usize + 4,p.len());
        for x in &p[4..]{pool.set(*x as usize);}
        let ok=tab.feasible(p[0],&mut pool,p[1] as usize,p[2]);
        print!("{}",ok as u8);
        while let Some(x)=pool.pop_first(){print!(" {}",x);}
        println!();
    }
}
"""


def conflict(x, y, kept):
    return (2*x-y in kept or 2*y-x in kept
            or ((x+y) % 2 == 0 and (x+y)//2 in kept))


def maximum(pool, kept):
    """Maximum size in the pair-conflict relaxation, omitting triple constraints."""
    neighbors = [sum(1 << j for j, y in enumerate(pool) if x != y and conflict(x, y, kept))
                 for x in pool]

    @lru_cache(None)
    def best(bits):
        if not bits:
            return 0
        i = (bits & -bits).bit_length() - 1
        tail = bits ^ (1 << i)
        return max(best(tail), 1 + best(tail & ~neighbors[i]))

    return best((1 << len(pool))-1)


def examples():
    rng = Random(14236514)
    for mask in [0, 65535, 0xffff0000, 0x55555555, 0xaaaaaaaa, 0xffffffff,
                 *(1 << i for i in range(32)), *(rng.getrandbits(32) for _ in range(90))]:
        kept = {x for i, x in enumerate(SEED) if (mask >> i) & 1}
        # An obligation is a right site r with a retained point 2*x-r.
        costs = {x: sum(2*x-r in kept for r in RIGHT) for x in OUT}
        for b in range(9):
            allowed = [x for x in OUT if costs[x] <= b]
            yield mask, 0, b, OUT, allowed, int(bool(allowed))
            few = sorted(rng.sample(OUT, 14))
            actual = [x for x in few if costs[x] <= b]
            best = maximum(actual, kept)
            if best:
                yield mask, best-1, b, few, actual, best
            yield mask, best, b, few, actual, best


def check(lines, cases, name):
    if len(lines) != len(cases):
        raise ValueError((name, len(lines), len(cases)))
    ruled = feasible = 0
    for i, (raw, (mask, k, b, pool, allowed, best)) in enumerate(zip(lines, cases)):
        ok, *filtered = map(int, raw.split())
        if filtered != allowed or ok not in (0, 1):
            raise ValueError((name, i, "incorrect cost filter", mask, b))
        if not ok:
            if k < best:
                raise ValueError((name, i, "discarded a feasible family", k, best))
            if len(filtered) > k:
                ruled += 1
        elif k < best:
            feasible += 1
    if min(ruled, feasible) == 0:
        raise ValueError("missing negative or positive controls")
    print(name, "tested", len(cases), "feasible", feasible, "conflict rejections", ruled)


def main():
    rows = list(examples())
    data = "".join(" ".join(map(str, (m, k, b, len(v), *v))) + "\n"
                   for m, k, b, v, _, _ in rows)
    with tempfile.TemporaryDirectory() as tmp:
        for name, token, driver, command in [
            ("halves.cpp", "int main(", CPP,
             [os.environ.get("CXX", "g++"), "-std=c++20", "-O3"]),
            ("halves_rust.rs", "fn main()", RS,
             [os.environ.get("RUSTC", "rustc"), "-O", "-A", "dead_code", "-A", "unused_imports"]),
        ]:
            text = (BASE / name).read_text(encoding="utf8")
            if text.count(token) != 1:
                raise ValueError("unexpected entry point in " + name)
            source = Path(tmp) / name
            source.write_text(text.split(token)[0] + driver, encoding="utf8")
            exe = source.with_suffix(".exe" if os.name == "nt" else "")
            subprocess.run([*command, str(source), "-o", str(exe)], check=True)
            lines = subprocess.run([str(exe)], check=True, input=data, capture_output=True,
                                   encoding="utf8").stdout.splitlines()
            check(lines, rows, name)
            # Confirm that the harness rejects a veto on a feasible configuration.
            first = next(i for i, row in enumerate(rows) if row[-1] > row[1])
            lines[first] = "0" + lines[first][1:]
            try:
                check(lines, rows, name)
            except ValueError as err:
                if "discarded a feasible family" not in str(err):
                    raise
            else:
                raise ValueError("negative control accepted")
    print("Checked", 128*9*len(OUT), "singleton costs per implementation and both mutations.")


if __name__ == "__main__":
    main()
