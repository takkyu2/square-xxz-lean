#!/usr/bin/env python3
"""Rebuild candidate certificates in isolation and compare the generated Lean sources.

This optional provenance check does not run Lean. Supply the input tree described
in docs/Certificates.md. Generated files are written under a
fresh .lake/regenerate-* directory. Some scripts resolve their destination relative
to their own code, so they run from copies in that new directory.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "XXZ"
GROUPS = {
    "prices": ["Checks", "Exhaust.lean", "Prices.lean", "ClusterInput.lean"],
    "strips": ["SheetData"],
    "frequency": ["BandsSeeds.lean", "Tiled"],
    "moments": ["TraceRules.lean", "TraceVectors.lean", "Measures", "Spatial", "Atlas"],
    "directions": ["PrismX.lean", "PrismZ.lean", "SpinData", "Concert", "Pigment", "Chord", "Surf"],
    "height": ["Lace", "Weft"],
}
TILES = ["axis9500", "singlet", "a1002", "a1010", "a1020", "a1040",
         "a1070", "a1100", "a1190"]


# shapes3 chooses the first witness in the spin-word enumeration. The C++
# products and the pure Python fallback can enumerate valid words in different
# orders. Rebuild the same enumeration used by the committed directions.
PRODUCTS = {
    "integer_kernel.cpp": "3554ec910f24669dc13fc2c67d3796daebe14145ba133bc93eb686e6f8f05a51",
    "pauli_kernel.cpp": "81452fe5cbdb48dde05754f58601441a2ef479984bd3c47a43e1bb24938275fa",
    "dot_kernel.cpp": "785f73a07365e6867c91dbdf7871d013ba25aa24e72ea5728f9d74942dc27469",
}


def product_library(sq, work):
    files = []
    for name, digest in PRODUCTS.items():
        path = sq / name
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected integer product source {name}")
        files.append(path)
    dest = work / "products.so"
    with (work / "products.log").open("xb") as log:
        subprocess.run(["c++", "-std=c++17", "-O3", "-shared", "-fPIC", *files, "-o", dest],
                       cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
    return dest


def memory():
    with open("/proc/meminfo") as f:
        return next(int(s.split()[1]) for s in f if s.startswith("MemAvailable:"))


def sources(root, entries):
    files = set()
    for key in entries:
        path = root / key
        subset = [path] if key.endswith(".lean") else list(path.rglob("*.lean"))
        if not subset or not all(p.is_file() and not p.is_symlink() for p in subset):
            raise ValueError(f"Missing or irregular files at {path}")
        files.update(p.relative_to(root) for p in subset)
    return files


def identical(out, group):
    expected = sources(DATA, GROUPS[group])
    found = {p.relative_to(out) for p in out.rglob("*.lean")}
    if group in ("directions", "moments"):
        for n in TILES:
            key = Path("Tiled") / (n.capitalize() + "Bounds.lean")
            if (out / key).read_bytes() != (DATA / key).read_bytes():
                raise ValueError(f"Changed frequency input {key}")
            found.remove(key)
    if group == "directions":
        # cohort.make calls measures.all_rows and emits these same two files.
        # Compare them as well, but only count them in the moments inventory.
        for key in ("TraceRules.lean", "TraceVectors.lean"):
            if (out / key).read_bytes() != (DATA / key).read_bytes():
                raise ValueError(f"Different shared moment file {key}")
            found.remove(Path(key))
    if expected != found:
        raise ValueError(f"Different file inventory for {group}: {sorted(expected ^ found)[:15]}")
    count, h = 0, sha256()
    for path in sorted(expected):
        data = (out / path).read_bytes()
        if data != (DATA / path).read_bytes():
            raise ValueError(f"Different contents for XXZ/{path}")
        h.update(str(path).encode() + b"\0" + data + b"\0")
        count += len(data)
    print(group, len(expected), count, h.hexdigest(), flush=True)


def compare(checks, group, parent):
    folder = parent / group
    out = folder / "XXZ"
    out.mkdir(parents=True)
    tools = folder / "scripts"
    shutil.copytree(ROOT / "scripts", tools, ignore=shutil.ignore_patterns("*.lean", "__pycache__"))
    if group in ("directions", "height"):
        shutil.copytree(ROOT / "inputs", folder / "inputs")
    if group in ("directions", "moments"):
        (out / "Tiled").mkdir()
        for n in TILES:
            path = Path("Tiled") / (n.capitalize() + "Bounds.lean")
            shutil.copyfile(DATA / path, out / path)
    sq = checks / "square_heisenberg_neel"
    inputs = checks / "bm_onsite_s1s4_decisive" / "inputs"

    env = os.environ.copy()
    env.pop("SQUARE_INTEGER_LIBRARY", None)

    def check_memory():
        lo, _ = resource.getrlimit(resource.RLIMIT_AS)
        if not 0 < lo <= 16 * 2**30 or memory() < 40 * 2**20 + lo // 1024:
            raise RuntimeError("Check the address-space limit and available memory")

    def run(name, *args, stdout=None, cwd=folder):
        tag = name.replace("/", "-") + ("-" + args[-1] if name == "tiles" else "")
        check_memory()
        with (folder / (tag + ".log")).open("xb") as log:
            cmd = [sys.executable, "-B", tools / (name + ".py"), *args]
            if stdout:
                with (out / stdout).open("xb") as stream:
                    subprocess.run(cmd, stdout=stream, stderr=log, cwd=cwd, env=env, check=True)
            else:
                subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, cwd=cwd, env=env, check=True)

    if group == "prices":
        run("cluster", stdout="ClusterInput.lean")
        run("prices/generate", inputs / "holes.npz", cwd=out)
        run("prices/split")
    elif group == "frequency":
        run("angles", sq, stdout="BandsSeeds.lean")
        run("panels", sq, out / "Tiled")
        for name in TILES:
            src = sq / "order_proofs" if name.startswith("axis") else inputs
            run("tiles", sq, src, out / "Tiled", name)
    elif group == "moments":
        for script in ("dots", "measures", "traces", "atlas"):
            run(script, "--checks", checks)
    elif group == "directions":
        run("spindata", "--checks", checks)
        check_memory()
        env["SQUARE_INTEGER_LIBRARY"] = str(product_library(sq, folder))
        run("west", "--checks", checks)
    elif group == "strips":
        run("sheet", "--checks", checks)
    elif group == "height":
        run("border", "--checks", checks)
    identical(out, group)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checks", required=True, type=Path)
    parser.add_argument("--group", choices=list(GROUPS))
    args = parser.parse_args()
    if len(os.sched_getaffinity(0)) != 1:
        parser.error("Use taskset to allocate one CPU")
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Python assertions must be enabled")
    os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
                      NUMEXPR_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1", BLIS_NUM_THREADS="1",
                      LEAN_NUM_THREADS="1", PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
    root = args.checks.resolve(strict=True)
    (ROOT / ".lake").mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="regenerate-", dir=ROOT / ".lake"))
    print(f"Logs and generated sources in {work}", file=sys.stderr, flush=True)
    for group in [args.group] if args.group else GROUPS:
        compare(root, group, work)


if __name__ == "__main__":
    main()
