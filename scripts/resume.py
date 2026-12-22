#!/usr/bin/env python3
"""Continue the interrupted standard run on its own trusted persistent disk.

For this recorded run only. A new verification always uses scripts/verify.sh,
which builds from scratch. Do not use this script with third-party objects.
The existing inputs, job commands and checker files remain frozen.
"""
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys
import time

from check import (CONFIG, CPUS, FINAL, GIB, JOBS, MATHLIB, ROOT, audit, axiom_check,
                   budget, commands, dependency_plan, digest, dispatch, fingerprint,
                   log_path, one, require, schema_validate)

WORK = ROOT / ".lake/verify-pv21gmbw"
RUN = ROOT / ".lake/standard-b3760642e"
REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
HEADER = b"olean\x02\x014.36.0".ljust(40, b"\0") + REV.encode()
FINAL_HASH = "8b3c32d847480ee5c38ca2b79275221a37882c63e5e9e586b0b55327168b74aa"
START_HASH = "6d9d0f73e18940628dd4d214328f11d93e130ddef484febc7288185bb3cf5be3"


def verify_sources(names, imports):
    info = json.loads((ROOT / "docs/records/initial.json").read_text())
    before = info["original_names"]
    require(len(before) == 131 and names[:len(before)] == before, "Original targets changed")
    require(len(names) == 132 and len(imports) == 33490, "Wrong final inventory")
    added = {Path(p) for p in info["added"]}
    require(len(added) == 456 and added <= imports.keys(), "Bad extension list")
    frozen = imports.keys() - FINAL - added
    require(len(frozen) == 33030 and all(imports[p] <= frozen for p in frozen),
            "Original dependency closure changed")
    old_log = (RUN / "record.log").read_text().splitlines()
    require(f"Job reports in {WORK}" in old_log, "Missing run identity")
    require(f"Frozen 33030 supporting modules, SHA256 {START_HASH}" in old_log,
            "Missing original source digest")
    require(digest(frozen | set(CONFIG)) == START_HASH, "Frozen inputs changed")
    print("Original 33030 supporting modules and configuration match", START_HASH, flush=True)
    marker = WORK / "finalize"
    require(sha256(marker.read_bytes()).hexdigest() ==
            "05acf9882c81688e8b2174c610f98083c369d5192966a830d399570d1ee3f27e",
            "Missing original finalization manifest")
    for line in marker.read_text().splitlines():
        expected, name = line.split("  ", 1)
        require(sha256(Path(name).read_bytes()).hexdigest() == expected, "Changed " + name)
    require(fingerprint(imports) == FINAL_HASH, "Final sources or check configuration changed")
    print("Finalized inputs match", FINAL_HASH, flush=True)
    return frozen


def outputs(path):
    log = log_path(WORK, path)
    files = [log, log.with_suffix(".time")]
    if path not in (Path("Axioms.lean"), Path("scripts/Interface.lean")):
        dest = WORK / "lib" / path
        files.extend(dest.with_suffix(s) for s in
                     (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"))
    return files


def inspect(path, args, start):
    files = outputs(path)
    log, timing = files[:2]
    for p in files:
        require(not p.is_symlink(), f"Symlink in job outputs {p}")
    if not any(p.exists() for p in files):
        return None
    if not timing.is_file() or timing.stat().st_size == 0:
        return "interrupted"
    report = timing.read_text()
    limit = (budget(path) + 22 * GIB) * 1024
    command = " ".join(["prlimit", f"--as={limit}:{limit}", "--", *args])
    require(report.startswith(f'\tCommand being timed: "{command}"\n') and
            report.endswith("\tExit status: 0\n") and "terminated by signal" not in report,
            f"Check unsuccessful job or command mismatch for {path}")
    if not all(p.is_file() for p in files):
        return "incomplete"
    end = timing.stat().st_mtime_ns
    if not all(start <= p.stat().st_mtime_ns <= end for p in files):
        return "outside job times"
    require("declaration uses" not in log.read_text() or path == Path("Challenge.lean"),
            f"Proof warning in {path}")
    for p in files[2:]:
        with p.open("rb") as f:
            if f.read(len(HEADER)) != HEADER or p.stat().st_size < 96:
                return "incomplete Lean object"
    return "completed"


def snapshot(paths, dest):
    h = sha256()
    with dest.open("xb") as manifest:
        for job in sorted(paths):
            for p in outputs(job):
                with p.open("rb") as f:
                    key = sha256()
                    while chunk := f.read(1048576):
                        key.update(chunk)
                line = (key.hexdigest() + "  " + str(p.relative_to(ROOT)) + "\n").encode()
                manifest.write(line)
                h.update(line)
    return h.hexdigest()


def resume(jobs, frozen, workdir, env, first):
    dependency_plan(jobs)
    start = (RUN / "host.log").stat().st_mtime_ns
    flags = {}
    for i, (path, (_, args)) in enumerate(jobs.items(), 1):
        result = inspect(path, args, start)
        if result:
            require(not first or path in frozen, f"Job not in original queue: {path}")
            flags[path] = result
        if i % 5000 == 0:
            print("Scanned", i, "job paths", flush=True)
    kept = {p for p in flags if flags[p] == "completed"}
    while True:
        invalid = {p for p in kept if not jobs[p][0] <= kept}
        if not invalid:
            break
        for p in invalid:
            flags[p] = "incomplete dependency"
        kept -= invalid
    print(f"Retain {len(kept)} completed jobs, {len(flags) - len(kept)} partial, "
          f"{len(jobs) - len(flags)} unstarted", flush=True)
    require(len(kept) >= 31250, "Insufficient verified outputs to resume this run")
    # Only move outputs of incomplete jobs, never the source tree or any completed dependency.
    with (workdir / "interrupted.tsv").open("x") as report:
        for p in sorted(flags.keys() - kept):
            print(p, flags[p], sep="\t", file=report)
            for f in outputs(p):
                if f.exists():
                    dst = workdir / "partial" / f.relative_to(WORK)
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    f.rename(dst)
    prior = snapshot(kept, workdir / "before.sha256")
    print("Retained logs and objects SHA256", prior, flush=True)
    pending = {p: (deps - kept, args) for p, (deps, args) in jobs.items() if p not in kept}
    require(kept.isdisjoint(pending) and kept | pending.keys() == jobs.keys(),
            "Omitted or repeated jobs")
    print(f"Continuing with {len(pending)} of {len(jobs)} jobs, concurrency at most {JOBS}",
          flush=True)
    dispatch(WORK, pending, env)
    after = snapshot(kept, workdir / "after.sha256")
    require(after == prior, "A retained output changed during continuation")
    print("Retained logs and objects unchanged", after, flush=True)


def final_audit(work, names, imports):
    # Same fixed-order output checks as the unmodified check.build.
    ax = Path("Axioms.lean")
    iface = Path("scripts/Interface.lean")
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
    return result + diag


def main():
    start = time.monotonic()
    require(len(sys.argv) == 2 and re.fullmatch(r"resume[1-9][0-9]*", sys.argv[1]),
            "Specify the next continuation name")
    require(0 < JOBS <= len(CPUS), "Requested more workers than allocated CPUs")
    require(not (WORK / "verified.txt").exists(), "Already verified")
    require(WORK.parent == ROOT / ".lake" and WORK.is_dir() and not WORK.is_symlink(),
            "Wrong checkpoint")
    lock = (RUN / "continue.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    sub = RUN / sys.argv[1]
    sub.mkdir()
    print("Resuming", WORK, "in", sub, flush=True)
    version = one(["lean", "--version"])
    require(version.startswith("Lean (version 4.36.0,") and REV in version, "Wrong Lean version")
    prefix = Path(one(["lean", "--print-prefix"]))
    require(one(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"]) == MATHLIB,
            "Unexpected Mathlib checkout")
    print(version, flush=True)
    names, imports, obj = audit()
    schema_validate(obj)
    frozen = verify_sources(names, imports)
    lib = WORK / "lib"
    require(lib.is_dir() and not lib.is_symlink(), "Missing run library")
    paths = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib.resolve()), *paths]))
    jobs = commands(imports, lib, prefix)
    resume(jobs, frozen, sub, env, sys.argv[1] == "resume1")
    proof = final_audit(WORK, names, imports)
    commit = FINAL_HASH
    report = ["Lean 4.36.0", f"Mathlib {MATHLIB}", "v0.4 schema OK", f"Sources SHA256 {commit}",
              f"{len(names)} public theorems, {len(imports)} modules, source audit OK"]
    report += proof
    print("\n".join(report), flush=True)
    results = ["Standard Lean passed (external replay not requested)"]
    print("\n".join(results), flush=True)
    require(commit == fingerprint(imports), "Sources changed during verification")
    data = "\n".join(report + results) + "\n"
    for target in (WORK / "verified.txt", ROOT / "docs/verified.txt"):
        with target.open("x") as f:
            f.write(data)
    print(f"All checks passed in {time.monotonic() - start:.2f} seconds after resumption", flush=True)


if __name__ == "__main__":
    main()
