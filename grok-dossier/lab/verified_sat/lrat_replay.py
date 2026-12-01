#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed replay of finite Grok G2 UNSAT receipts. See README.md."""

import argparse
from contextlib import contextmanager
import hashlib
import heapq
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEX = re.compile(r"[0-9a-f]{64}")
PROOF_FIELDS = ("cnf_sha256", "proof_sha256")


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def digest(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def jsonl(path):
    with path.open(encoding="utf-8") as stream:
        for n, line in enumerate(stream, 1):
            try:
                value = json.loads(line)
            except (ValueError, TypeError) as exc:
                raise ValueError(f"{path}:{n}: invalid JSON") from exc
            if not isinstance(value, dict):
                raise ValueError(f"{path}:{n}: expected an object")
            yield value


def key(row):
    k, n, r = (row.get(field) for field in ("k", "N", "claimed_r"))
    if any(type(value) is not int for value in (k, n, r)):
        raise ValueError("k, N and claimed_r must be integers")
    if k not in (3, 4, 5, 6) or not (0 <= r < n):
        raise ValueError(f"invalid nontrivial upper-bound row: {(k, n, r)}")
    return k, n, r


def rows():
    cases = {}
    seen = set()
    for k in (3, 4, 5, 6):
        for row in jsonl(HERE.parent / f"g2_k{k}.jsonl"):
            if not any(field in row for field in PROOF_FIELDS):
                if row.get("unsat") != "trivial (T>N)" or row.get("claimed_r") != row.get("N"):
                    raise ValueError(f"unexpected uncertified input row: {row.get('N')}")
                continue
            ident = key(row)
            if ident[0] != k or ident[:2] in seen:
                raise ValueError(f"misfiled or duplicate source row: {ident}")
            if any(not digest(row.get(field)) for field in PROOF_FIELDS):
                raise ValueError(f"missing or malformed source hashes: {ident}")
            seen.add(ident[:2])
            cases[ident] = row
    return cases


def satisfies_receipt(row, expected):
    """Check receipt fields, not the proof itself. Booleans must really be JSON booleans."""
    return (
        key(row) == key(expected)
        and type(row.get("threshold")) is int
        and row["threshold"] == expected["claimed_r"] + 1
        and row.get("cnf_sha256_match") is True
        and row.get("drup_sha256_match") is True
        and row.get("drat_trim") == "VERIFIED"
        and row.get("cake_lpr") == "s VERIFIED UNSAT"
        and digest(row.get("lrat_sha256"))
        and type(row.get("lrat_bytes")) is int
        and row["lrat_bytes"] > 0
        and all(row.get(field) == expected[field] for field in ("lrat_sha256", "lrat_bytes") if field in expected)
        and all(row[field] == expected[field] for field in PROOF_FIELDS if field in row)
    )


def current_receipt(receipt, expected, tools):
    return (satisfies_receipt(receipt, expected)
            and all(receipt.get(field) == expected[field] for field in PROOF_FIELDS)
            and receipt.get("tool_hashes") == tools)


def matching_checkpoints(path, cases, tools):
    if not path.exists():
        return set()
    done = set()
    for receipt in jsonl(path):
        ident = key(receipt)
        expected = cases.get(ident)
        if expected is None:
            raise ValueError(f"checkpoint is not in current input: {ident}")
        if current_receipt(receipt, expected, tools):
            if ident in done:
                raise ValueError(f"duplicate successful current checkpoint: {ident}")
            done.add(ident)
    return done


def bind_archive(path, cases):
    bound = {}
    for receipt in jsonl(path):
        ident = key(receipt)
        if ident in bound or ident not in cases or not satisfies_receipt(receipt, cases[ident]):
            raise ValueError(f"invalid, unknown or duplicate archival receipt: {ident}")
        bound[ident] = dict(cases[ident], lrat_sha256=receipt["lrat_sha256"], lrat_bytes=receipt["lrat_bytes"])
    missing = cases.keys() - bound.keys()
    if missing:
        raise ValueError(f"{len(missing)} archival receipts are missing")
    # Preserve the source-ledger order used for stable historical sharding.
    return {ident: bound[ident] for ident in cases}


def archival_receipts(path, cases):
    return len(bind_archive(path, cases))


def verified_call(args, expected, timeout):
    proc = subprocess.run(args, capture_output=True, text=True, errors="replace", timeout=timeout)
    lines = (line.strip() for line in proc.stdout.splitlines())
    verdicts = [line for line in lines if line.split(maxsplit=1)[:1] == ["s"]]
    if proc.returncode != 0 or verdicts != [expected]:
        raise ValueError(
            f"{args[0]} did not verify (exit={proc.returncode}, statuses={verdicts!r}): "
            f"{proc.stderr[-400:]}"
        )


def write_drup(path, proof):
    """Stream the G2 archive's LF-delimited format, including its final newline."""
    with path.open("w", encoding="ascii", newline="\n") as stream:
        if not proof:
            stream.write("\n")
        for line in proof:
            stream.write(line + "\n")


def replay(row, args, tools):
    # Optional dependency: receipt auditing is usable on low-dependency systems.
    if str(HERE.parent) not in sys.path:
        sys.path.insert(0, str(HERE.parent))
    from g2_sat_cert import cnf
    from pysat.solvers import Solver

    k, n, r = key(row)
    threshold = r + 1
    with tempfile.TemporaryDirectory(prefix=f"erdos142-k{k}-n{n}-", dir=args.tmp_dir) as temp:
        base = Path(temp)
        dimacs, drup, lrat = (base / filename for filename in ("instance.cnf", "proof.drup", "proof.lrat"))
        formula = cnf(k, n, threshold)
        # Write the historical Linux bytes directly, including on Windows.
        with dimacs.open("w", encoding="ascii", newline="\n") as stream:
            formula.to_fp(stream)
        if sha(dimacs) != row["cnf_sha256"]:
            raise ValueError(f"CNF hash differs from archived input: {(k, n, r)}")
        with Solver(name="glucose4", bootstrap_with=formula.clauses, with_proof=True) as solver:
            if solver.solve() is not False:
                raise ValueError(f"solver did not return UNSAT: {(k, n, r)}")
            proof = solver.get_proof()
        if proof is None:
            raise ValueError("solver did not emit a DRUP proof")
        write_drup(drup, proof)
        del proof
        if sha(drup) != row["proof_sha256"]:
            raise ValueError(f"DRUP hash differs from archived input: {(k, n, r)}")
        verified_call([str(args.drat_trim), str(dimacs), str(drup), "-L", str(lrat),
                       "-t", str(args.timeout)], "s VERIFIED", args.timeout)
        if not lrat.is_file() or lrat.stat().st_size == 0:
            raise ValueError("no LRAT output was produced")
        lrat_hash, size = sha(lrat), lrat.stat().st_size
        if (lrat_hash, size) != (row["lrat_sha256"], row["lrat_bytes"]):
            raise ValueError(f"LRAT differs from archived digest or size: {(k, n, r)}")
        verified_call([str(args.cake_lpr), str(dimacs), str(lrat),
                       "--CML_HEAP_SIZE=2048", "--CML_STACK_SIZE=256"], "s VERIFIED UNSAT", args.timeout)
        return {
            "k": k, "N": n, "claimed_r": r, "threshold": threshold,
            **{field: row[field] for field in PROOF_FIELDS},
            "cnf_sha256_match": True, "drup_sha256_match": True,
            "drat_trim": "VERIFIED", "cake_lpr": "s VERIFIED UNSAT",
            "lrat_sha256": lrat_hash, "lrat_bytes": size,
            "tool_hashes": tools,
        }


def historical_cost(row):
    cost = float(row.get("unsat_s", 0)) + float(row.get("drat_trim_s", 0))
    if not math.isfinite(cost) or cost < 0:
        raise ValueError(f"invalid historical cost for {key(row)}")
    return cost


def shard_cases(cases, workers, schedule="balanced"):
    """Offer both the cost-balanced schedule and the original stable round-robin."""
    if schedule == "historical":
        ordered = sorted(cases.items(), key=lambda pair: historical_cost(pair[1]))
        return [ordered[i::workers] for i in range(workers)]
    shards = [[] for _ in range(workers)]
    # Use count as a secondary weight to spread zero-cost rows across workers.
    queue = [(0.0, 0, worker) for worker in range(workers)]
    heapq.heapify(queue)
    ordered = sorted(cases.items(), key=lambda pair: (-historical_cost(pair[1]), pair[0]))
    for ident, row in ordered:
        cost, count, worker = heapq.heappop(queue)
        shards[worker].append((ident, row))
        heapq.heappush(queue, (cost + historical_cost(row), count + 1, worker))
    return shards


@contextmanager
def checkpoint_lock(path):
    # The sidecar stays at a stable pathname while the receipts file is replaced.
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_name(path.name + ".lock").open("a+b") as lock:
        if os.name == "nt":
            import msvcrt
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def save_receipt(path, receipt, cases, tools):
    ident = key(receipt)
    if ident not in cases or not current_receipt(receipt, cases[ident], tools):
        raise ValueError(f"Cannot save an unverified current receipt: {ident}")
    with checkpoint_lock(path):
        if ident in matching_checkpoints(path, cases, tools):
            return False
        records = list(jsonl(path)) if path.exists() else []
        # A crash may leave a scratch file, but never an incomplete JSON line in the checkpoint.
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
            incoming = Path(stream.name)
        try:
            with incoming.open("w", encoding="utf-8", newline="\n") as stream:
                for item in records:
                    if key(item) != ident:
                        stream.write(json.dumps(item, sort_keys=True) + "\n")
                stream.write(json.dumps(receipt, sort_keys=True) + "\n")
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(incoming, path)
        finally:
            incoming.unlink(missing_ok=True)
    return True


def checker_path(explicit, name):
    if explicit is not None:
        return explicit.resolve(strict=True)
    found = shutil.which(name)
    if found:
        return Path(found).resolve()
    # Historical hosts installed both programs here without exporting PATH.
    return (Path("/workspace/tools") / name / name).resolve(strict=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=int, nargs="?", default=0)
    parser.add_argument("workers", type=int, nargs="?", default=1)
    parser.add_argument("--check-archive", action="store_true")
    parser.add_argument("--case", nargs=2, type=int, metavar=("K", "N"),
                        help="replay a single archived problem at its recorded threshold")
    parser.add_argument("--schedule", choices=("balanced", "historical"), default="balanced")
    parser.add_argument("--drat-trim", type=Path)
    parser.add_argument("--cake-lpr", type=Path)
    parser.add_argument("--tmp-dir", type=Path)
    parser.add_argument("--timeout", type=int, default=40_000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    if not 0 <= args.worker < args.workers or args.timeout < 1:
        parser.error("require 0 <= worker < workers and a positive timeout")
    cases = rows()
    archive = HERE / "results.jsonl"
    cases = bind_archive(archive, cases)
    selected = cases
    if args.check_archive:
        if args.case:
            parser.error("--check-archive checks the whole receipt ledger")
        print(f"{len(cases)} archived receipt records agree with the instance table; no proofs rerun.")
        return
    if args.case:
        if args.workers != 1:
            parser.error("--case requires a single worker")
        k, n = args.case
        selected = {ident: row for ident, row in cases.items() if ident[:2] == (k, n)}
        if len(selected) != 1:
            parser.error("no unique archived nontrivial case at the requested k and N")
        default_output = HERE / f"replay-k{k}-n{n}.jsonl"
    else:
        default_output = HERE / f"replay-{args.worker}-of-{args.workers}.jsonl"
    out = (args.output or default_output).resolve()
    inputs = [archive, *(HERE.parent / f"g2_k{k}.jsonl" for k in (3, 4, 5, 6))]
    if any(out == path.resolve() or (out.exists() and out.samefile(path)) for path in inputs):
        parser.error("choose an output distinct from all archived input and receipt files")
    if args.tmp_dir:
        args.tmp_dir.mkdir(parents=True, exist_ok=True)
    args.drat_trim = checker_path(args.drat_trim, "drat-trim")
    args.cake_lpr = checker_path(args.cake_lpr, "cake_lpr")
    tools = {"drat_trim": sha(args.drat_trim), "cake_lpr": sha(args.cake_lpr)}
    with checkpoint_lock(out):
        done = matching_checkpoints(out, cases, tools)
    for ident, row in shard_cases(selected, args.workers, args.schedule)[args.worker]:
        if ident in done:
            continue
        t = time.monotonic()
        receipt = replay(row, args, tools)
        receipt["total_s"] = round(time.monotonic() - t, 3)
        if save_receipt(out, receipt, cases, tools):
            print(json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
