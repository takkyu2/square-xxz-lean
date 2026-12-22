#!/usr/bin/env python3
"""One clean Lean schedule and fixed-order audits, with optional Palomar replay."""
import difflib
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import resource
import subprocess as sp
import sys
import tempfile
import time

from surface import AX, ROOT, MATHLIB, audit, read, require, schema_validate

os.chdir(ROOT)
JOBS = int(os.environ["JOBS"])
CPUS = sorted(os.sched_getaffinity(0))
KERNELS = ["con-ron", "nanoda", "Lean default"]
# With one worker, asynchronous declarations may still reserve a thread stack
# per blocked elaboration task. Keep one synchronous elaborator per file.
LEAN = ["lean", "-j1", "-DElab.async=false", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
# Admission reservations in KiB. Large read-only imports are shared. Account for
# private memory separately from the address-space ceiling on each Lean process.
GIB = 1024 * 1024
RESERVE = 40 * GIB


def budget(job):
    group, stem = job.parent.name, job.stem
    if job in (Path("Solution.lean"), Path("Axioms.lean"), Path("scripts/Interface.lean"),
               Path("XXZ/Results.lean")):
        return 40 * GIB
    if group == "Weft":
        if stem.startswith(("BindLeaf", "Bill", "Tile", "Skew", "Cell", "Vertical")):
            return 14 * GIB
        if stem.startswith(("BindRoot", "BindFork")):
            return 7 * GIB
        return 6 * GIB
    if group == "Concert" and stem.startswith("VectorBand"):
        size = job.stat().st_size
        return (16 if size > 960000 else 10 if size > 230000 else 8) * GIB
    if group in ("Pigment", "Chord", "Surf", "Concert", "Tiled", "Lace", "SpinData"):
        return (10 if stem.startswith(("Moments", "Final", "ScalarBand")) else 6) * GIB
    if group == "Atlas":
        return (25 if "By" in stem and job.stat().st_size > 235000 else 12) * GIB
    if group == "Measures":
        return 20 * GIB
    if group == "SheetData" or stem.startswith("PlanePayment"):
        return 54 * GIB
    if stem.startswith("PlaneCentre") or stem in ("Receipt0", "PrismRate"):
        return 24 * GIB
    return 10 * GIB


def headroom(pid, amount):
    # /usr/bin/time owns the child. The kernel has already charged its live
    # anonymous pages against MemAvailable, so reserve only the remaining growth.
    try:
        children = Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
        if len(children) == 1:
            for line in Path(f"/proc/{children[0]}/status").read_text().splitlines():
                if line.startswith("RssAnon:"):
                    return max(0, amount - int(line.split()[1]))
    except OSError:
        pass
    return amount


def available():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1])
    raise SystemExit("No MemAvailable counter")


def one(args):
    return sp.check_output(["taskset", "-c", str(CPUS[0]), *args], text=True).strip()


def axiom_check(log, names):
    seen = []
    for line in re.sub(r",\n[ \t]+", ", ", log).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report " + line)
        seen.append(m[1])
    require(seen == names, "Axiom audit incomplete or out of order")
    return [f"'{n}' depends on axioms: [{', '.join(AX)}]" for n in seen]


def log_path(work, job):
    return work / (str(job).replace("/", ".") + ".log")


def dependency_plan(jobs):
    # Each import is visited once in each direction. Prefer the longest
    # remaining dependency chain, using the relative path to break ties.
    missing = {job: len(deps) for job, (deps, _) in jobs.items()}
    followers = {job: [] for job in jobs}
    for job, (deps, _) in jobs.items():
        for dep in deps:
            require(dep in jobs, f"Unresolved import {dep} in {job}")
            followers[dep].append(job)
    remaining = missing.copy()
    order = [job for job in jobs if not remaining[job]]
    for job in order:
        for other in followers[job]:
            remaining[other] -= 1
            if not remaining[other]:
                order.append(other)
    require(len(order) == len(jobs), "Cyclic import graph")
    rank = {}
    for job in reversed(order):
        rank[job] = 1 + max((rank[other] for other in followers[job]), default=0)
    return missing, followers, rank


def dispatch(work, jobs, environment, finish=None):
    missing, followers, rank = dependency_plan(jobs)
    active, free, ready = {}, set(CPUS[:JOBS]), {}
    limits = resource.getrlimit(resource.RLIMIT_AS)
    require(0 < limits[0] <= 144 * 2**30, "Missing address-space limit")
    peak, low, failed, done = 0, available(), [], 0
    start = time.monotonic()

    def enqueue(job):
        heapq.heappush(ready.setdefault(budget(job), []), (-rank[job], job))

    for job in jobs:
        if not missing[job]:
            enqueue(job)
    while done < len(jobs) or finish is not None:
        if done == len(jobs):
            # A maintainer recording a baseline may still be working on the
            # last theorems while the immutable libraries are being checked.
            # Extend the same queue once. Each job runs once in a new directory.
            full = finish()
            finish = None
            require(all(full.get(p) == jobs[p] for p in jobs), "Frozen plan changed")
            extra = {p: (deps - jobs.keys(), args) for p, (deps, args) in full.items()
                     if p not in jobs}
            require(extra, "No final jobs")
            missing, followers, rank = dependency_plan(extra)
            jobs = full
            print(f"Extended to {len(jobs)} jobs, {len(extra)} added", flush=True)
            for job in extra:
                if not missing[job]:
                    enqueue(job)
        mem = available()
        low = min(mem, low)
        space = mem - RESERVE - sum(headroom(pid, item[3]) for pid, item in active.items())
        while free and not failed:
            choices = [(heap[0], cost) for cost, heap in ready.items() if heap and cost <= space]
            if not choices:
                break
            (_, job), cost = min(choices)
            heapq.heappop(ready[cost])
            _, args = jobs[job]
            cpu = min(free)
            free.remove(cpu)
            log = log_path(work, job)
            limit = min(limits[0], (cost + 22 * GIB) * 1024)
            args = ["taskset", "-c", str(cpu), "/usr/bin/time", "-v", "-o",
                    str(log.with_suffix(".time")), "prlimit", f"--as={limit}:{limit}",
                    "--", *args]
            with log.open("wb") as f:
                p = sp.Popen(args, env=environment, stdout=f, stderr=sp.STDOUT)
            active[p.pid] = (p, job, cpu, cost)
            peak = max(peak, len(active))
            space -= cost
        if not active:
            if failed:
                break
            raise SystemExit(f"Insufficient memory to dispatch a job, MemAvailable {mem} KiB")
        pid, code = os.wait()
        p, job, cpu, _ = active.pop(pid)
        p.returncode = os.waitstatus_to_exitcode(code)
        free.add(cpu)
        if p.returncode:
            failed.append(job)
            continue
        done += 1
        for other in followers[job]:
            missing[other] -= 1
            if not missing[other]:
                enqueue(other)
        if done % 250 == 0 or done == len(jobs):
            print(f"{done}/{len(jobs)} jobs after {time.monotonic() - start:.1f}s, "
                  f"MemAvailable {mem} KiB", flush=True)
    for job in sorted(failed):
        print(log_path(work, job).read_text(), file=sys.stderr)
    require(not failed, "Failed jobs " + str(sorted(failed)))
    require(done == len(jobs), "Incomplete proof inventory")
    print(f"Peak concurrent jobs {peak}, minimum MemAvailable at dispatch {low} KiB", flush=True)


CONFIG = [Path(p) for p in ("scripts/Interface.lean", "lean-toolchain", "lakefile.toml",
                             "lake-manifest.json", "scripts/verify.sh", "scripts/check.py",
                             "scripts/surface.py")]
FINAL = {Path(p) for p in ("XXZ/Results.lean", "Challenge.lean", "Solution.lean",
                           "Axioms.lean", "scripts/Interface.lean")}


def digest(paths):
    sha = hashlib.sha256()
    for path in sorted(paths):
        sha.update(str(path).encode() + b"\0" + path.read_bytes() + b"\0")
    return sha.hexdigest()


def fingerprint(imports):
    return digest([*imports, *CONFIG, Path("comparator.json"), Path("formalization.yaml")])


def commands(imports, lib, prefix):
    jobs = {}
    ax = Path("Axioms.lean")
    iface = Path("scripts/Interface.lean")
    for path, deps in sorted(imports.items()):
        args = LEAN + [str(path)]
        if path != ax:
            out = (lib / path).with_suffix(".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            args += ["-o", str(out)]
        jobs[path] = (deps, args)
    dynlib = prefix / "lib/lean/libLake_shared.so"
    jobs[iface] = ({Path("Solution.lean"), Path("Challenge.lean")},
                   LEAN + [f"--load-dynlib={dynlib}", "--run", str(iface), "comparator.json"])
    return jobs


def build(work, names, imports, prefix):
    lib = work / "lib"
    lib.mkdir()
    # Exclude all objects from this project's previous Lake builds.
    paths = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib.resolve()), *paths]))
    jobs = commands(imports, lib, prefix)
    ax = Path("Axioms.lean")
    iface = Path("scripts/Interface.lean")
    commit = fingerprint(imports)
    finish = None
    if "--await-results" in sys.argv[1:]:
        jobs = {p: job for p, job in jobs.items() if p not in FINAL}
        frozen = set(jobs) | set(CONFIG)
        initial = digest(frozen)
        print(f"Frozen {len(jobs)} supporting modules, SHA256 {initial}", flush=True)
        marker = work / "finalize"

        def finish():
            nonlocal names, imports, commit
            print(f"Waiting for finalized sources, create {marker} when ready", flush=True)
            while not marker.is_file():
                time.sleep(10)
            require(initial == digest(frozen), "A frozen source or build input changed")
            old = names
            names, imports, obj = audit()
            schema_validate(obj)
            require(names[:len(old)] == old, "Previous theorems removed or reordered")
            commit = fingerprint(imports)
            return commands(imports, lib, prefix)

    print(f"One dependency schedule for {len(jobs)} jobs, concurrency at most {JOBS}", flush=True)
    dispatch(work, jobs, env, finish)
    result = []
    for path in sorted(imports):
        log = log_path(work, path).read_text()
        if path == ax:
            result.extend(axiom_check(log, names))
        elif path == Path("Challenge.lean"):
            require(log.count("declaration uses `sorry`") + log.count("declaration uses 'sorry'") ==
                    len(names), "Unexpected statement-only warning count")
        else:
            require("declaration uses" not in log, f"Proof warning in {path}")
    diag = log_path(work, iface).read_text().splitlines()
    require(len(diag) == 4 and diag[0] == f"comparator.json declarations match for {len(names)} targets"
            and diag[1] == "comparator.json dependencies satisfy the permitted list"
            and re.fullmatch(r"Axioms checked for [1-9]\d* theorems including support modules", diag[2])
            and diag[3] == "Challenge and Solution were loaded independently", "Interface audit failed")
    return names, imports, commit, result + diag


def local_config(prefix):
    """Register only the two bundled tools used by PalomarTemplate's local check."""
    cfg = json.loads(read("comparator.json"))
    require(isinstance(cfg, dict) and "external_kernels" not in cfg,
            "The submitted configuration must omit external_kernels")
    cfg.pop("enable_nanoda", None)
    for exe in ["lake", "leanexport", "leanchecker", "nanoda_bin", "con-ron"]:
        require(os.access(prefix / "bin" / exe, os.X_OK), f"Missing bundled tool {exe}")
    cfg["external_kernels"] = {
        "nanoda": [str(prefix / "bin" / "nanoda_bin")],
        "con-ron": [str(prefix / "bin" / "con-ron"), "--jobs=2", "--verified"],
    }
    return cfg


def replay(work, prefix):
    log = work / "comparator.log"
    require(available() >= RESERVE + 4 * WORKER, "Insufficient memory for kernel replay")
    # The template invokes Comparator once. Never convert a nonzero exit to acceptance.
    with tempfile.NamedTemporaryFile(mode="w", dir=work, suffix=".json") as config:
        json.dump(local_config(prefix), config, indent=2)
        config.flush()
        args = ["taskset", "-c", str(CPUS[0]), "/usr/bin/time", "-v", "-o",
                str(work / "comparator.time"), "lake", "comparator", "--config", config.name]
        print(f"Running lake comparator --config with con-ron --jobs=2 --verified and nanoda, log in {log}", flush=True)
        with log.open("wb") as f:
            p = sp.run(args, stdout=f, stderr=sp.STDOUT)
    lines = log.read_text().splitlines()
    if p.returncode:
        print("\n".join(lines[-100:]), file=sys.stderr)
        raise SystemExit(f"Kernel replay failed with status {p.returncode}")
    ok = [k + " kernel accepts the solution" for k in KERNELS]
    require(sorted(line for line in lines if line.endswith(" kernel accepts the solution")) == sorted(ok),
            "Missing or unexpected kernel reports")
    require(lines.count("Your solution is okay!") == 1, "No final comparator acceptance")
    return ok + ["Your solution is okay!"]


def main():
    start = time.monotonic()
    require(0 < JOBS <= len(CPUS), "Requested more workers than allocated CPUs")
    names, imports, obj = audit()
    schema_validate(obj)
    version = one(["lean", "--version"])
    require(version.startswith("Lean (version 4.36.0,"), "Wrong Lean version")
    prefix = Path(one(["lean", "--print-prefix"]))
    palomar = "--palomar" in sys.argv[1:]
    if palomar:
        local_config(prefix)
    require(one(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"]) == MATHLIB,
            "Unexpected Mathlib checkout")
    work = Path(tempfile.mkdtemp(dir=ROOT / ".lake", prefix="verify-"))
    print(f"Job reports in {work}", flush=True)
    names, imports, commit, proof = build(work, names, imports, prefix)
    report = ["Lean 4.36.0", f"Mathlib {MATHLIB}", "v0.4 schema OK", f"Sources SHA256 {commit}",
              f"{len(names)} public theorems, {len(imports)} modules, source audit OK"]
    report += proof
    print("\n".join(report), flush=True)
    results = replay(work, prefix) if palomar else ["Standard Lean passed (external replay not requested)"]
    print("\n".join(results), flush=True)
    require(commit == fingerprint(imports), "Sources changed during verification")
    data = "\n".join(report + results) + "\n"
    new = work / "verified.txt"
    new.write_text(data)
    baseline = ROOT / "docs" / ("verified-palomar.txt" if palomar else "verified.txt")
    if "--record" in sys.argv[1:]:
        baseline.write_text(data)
    else:
        diff = list(difflib.unified_diff(read(baseline).splitlines(), data.splitlines()))
        require(not diff, "Verification baseline mismatch\n" + "\n".join(diff))
    print(f"All checks passed in {time.monotonic() - start:.2f} seconds", flush=True)


if __name__ == "__main__":
    main()
