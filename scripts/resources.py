#!/usr/bin/env python3
"""Summarize one completed scripts/verify.sh run, without starting Lean.

The argument is the 'Job reports in ...' directory. Keep its *.time, *.log and
verified.txt files. No object files are needed to reproduce this table.
"""
import argparse
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
import re
import shlex
import sys

ROOT = Path(__file__).resolve().parents[1]


def seconds(value):
    parts = value.split(":")
    if len(parts) not in (2, 3):
        raise ValueError(f"Unexpected GNU time interval {value}")
    total = Decimal(0)
    for part in parts:
        total = 60 * total + Decimal(part)
    return total


def measure(path, name):
    record = path.read_text(encoding="utf-8")

    def field(label):
        values = [line.split(": ", 1)[1] for line in record.splitlines()
                  if line.startswith("\t" + label + ": ")]
        if len(values) != 1:
            raise ValueError(f"Missing or duplicated {label} in {path}")
        return values[0]

    command = field("Command being timed")
    if (field("Exit status") != "0" or "terminated by signal" in record or
            not re.match(r'"prlimit --as=(\d+):\1 -- lean -j1 -DElab\.async=false ', command)
            or str(name) not in shlex.split(command[1:-1])):
        raise ValueError(f"Unexpected command or unsuccessful job in {path}")
    user = Decimal(field("User time (seconds)"))
    kernel = Decimal(field("System time (seconds)"))
    wall = seconds(field("Elapsed (wall clock) time (h:mm:ss or m:ss)"))
    rss = int(field("Maximum resident set size (kbytes)"))
    if min(user, kernel, wall, rss) < 0:
        raise ValueError(f"Invalid measurement in {path}")
    return (name, user, kernel, wall, rss)


def print_row(group, records):
    # Lexicographically first source for a tied maximum.
    slow = max(records, key=lambda r: r[3])
    peak = max(records, key=lambda r: r[4])
    user = sum(r[1] for r in records)
    kernel = sum(r[2] for r in records)
    print(group, len(records), f"{user:.2f}", f"{kernel:.2f}", f"{user + kernel:.2f}",
          f"{slow[3]:.2f}", slow[0], peak[4], peak[0], sep="\t")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path)
    args = parser.parse_args()
    src = [Path(s) for s in ("Axioms.lean", "Challenge.lean", "Solution.lean",
                             "scripts/Interface.lean")]
    for tree in ("XY", "XXZ"):
        src.extend(p.relative_to(ROOT) for p in (ROOT / tree).rglob("*.lean"))
    jobs = {str(p).replace("/", "."): p for p in sorted(src)}
    if len(jobs) != len(src):
        sys.exit("Duplicate job identifier")
    base = args.reports
    for suffix in [".time", ".log"]:
        data = {p.stem for p in base.glob("*.lean" + suffix) if p.is_file()}
        if data != jobs.keys():
            sys.exit(f"Different {suffix} inventory: {sorted(data ^ jobs.keys())[:8]}")
    baseline = (base / "verified.txt").read_bytes()
    if baseline != (ROOT / "docs/verified.txt").read_bytes():
        sys.exit("Report differs from the recorded standard Lean baseline")
    if f", {len(jobs) - 1} modules, source audit OK\n".encode() not in baseline:
        sys.exit("Module count differs from the recorded baseline")
    groups, total = defaultdict(list), []
    for key, path in jobs.items():
        result = measure(base / (key + ".time"), path)
        group = str(path.parent) if path.parts[0] in ("XY", "XXZ") else "entry"
        groups[group].append(result)
        total.append(result)
    print("group", "jobs", "user_s", "system_s", "cpu_s", "max_wall_s", "slowest",
          "max_rss_KiB", "largest_rss", sep="\t")
    for group in sorted(groups):
        print_row(group, groups[group])
    print_row("total", total)


if __name__ == "__main__":
    main()
