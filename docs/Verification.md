# Standard Lean Verification Record

[README](../README.md) · [Theorem index](Theorems.md) · [Statement audit](Audit.md) · [Certificate archive](Certificates.md)

All 132 public theorems in [Challenge.lean](../Challenge.lean) and their complete proof dependency graph through [Solution.lean](../Solution.lean) were verified with the standard Lean 4.36.0 kernel against Mathlib v4.36.0. Machine-independent verification records are archived in this directory:

| Record | Contents |
| --- | --- |
| [verified.txt](verified.txt) | Archived input SHA-256, axiom reports for all 132 public theorems, and declaration/interface audit summary |
| [records/standard-jobs.tsv](records/standard-jobs.tsv) | Per-directory job count, CPU time, and peak RSS breakdown across all 33,491 jobs |
| [records/initial.json](records/initial.json) | Frozen pre-resumption manifest separating the initial 33,030 modules from the final 461 jobs (`initial_source_commit` records the upstream development commit `b3760642e...` from the archived run) |

[Challenge.lean](../Challenge.lean) spans 961 physical lines (78,634 bytes) and contains exactly 132 `by sorry` placeholders, one at the end of each public theorem declaration. The proof closure contains zero `sorry` placeholders and zero `native_decide` calls.

| Audit step | Verified outcome |
| --- | --- |
| [Model and statement audit](../scripts/surface.py) | Exact agreement between the Mathlib-only specification, internal proof definitions, `Solution.lean`, `Axioms.lean`, and `comparator.json` |
| [Project metadata](../formalization.yaml) | Validated against the pinned `v0.4.schema.json`; all 132 targets match `comparator.json` |
| [Clean parallel build](../scripts/check.py) | All 33,490 Lean modules plus [scripts/Interface.lean](../scripts/Interface.lean) (33,491 jobs total) exited with code 0 |
| [Public axiom queries](../Axioms.lean) | All 132 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]` |
| [Separate-environment check](../scripts/Interface.lean) | `Lake.Check.compareAt` verified all 132 targets; `Lake.Check.checkAxioms` audited 89,572 declarations (public targets and supporting lemmas) with zero unauthorized axioms |

## Archived build environment and measurements

The archived run was executed on an x86-64 Linux workstation (AMD EPYC 9B45, 16 cores / 32 vCPU, 259,784,544 KiB RAM, no swap, 600 GB disk with 437 GiB free at start) using Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake `5.0.0-src+611c117`, Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), Python 3.12.3, and `jsonschema` 4.26.0.

### Preemption and deterministic resumption

The archived run started on 2026-12-21 01:34:12 UTC with `scripts/verify.sh --record --await-results` and completed on 2026-12-21 12:34:19 UTC (wall-clock span 11 h 00 min 07 s, including VM downtime and disk verification). After a preemptible VM interruption, [scripts/resume.py](../scripts/resume.py) (preserved here as a historical continuation script tied to that run's `.lake/verify-pv21gmbw` and `.lake/standard-b3760642e` directories) resumed on the same persistent work directory:

1. Every completed job was verified for matching launch arguments, virtual-memory limits, exit code 0, all five Lean output artifacts, toolchain header, and complete verified dependencies; **31,414 completed jobs** were retained.
2. The 30 in-flight jobs were isolated and re-run alongside the 2,047 unstarted jobs (**2,077 jobs** run in 2,856.5 s wall-clock after resumption) using the same [parallel scheduler](../scripts/check.py#L120).
3. Before and after running the remaining jobs, the SHA-256 manifest of all retained logs and artifacts matched `384d3ed24ad195c8be0700b3646fe394e60e7dc27a106bf957d8a278887a2c04`.
4. After all 33,491 jobs completed, [scripts/resume.py](../scripts/resume.py#L155) validated all logs in fixed path order, executed [scripts/Interface.lean](../scripts/Interface.lean), and re-verified the input SHA-256 digest.

### Resource summary

| Metric | Measured value |
| --- | ---: |
| Completed jobs | 33,491 |
| Total user CPU time | 627,162.32 s |
| Total system CPU time | 30,488.27 s |
| Total CPU time | 657,650.59 s (182.68 CPU-hours) |
| Peak single-job RSS | 46,922,584 KiB (44.75 GiB) |
| Longest single job | 372.77 s (`XXZ/Atlas/ScalarBand225By200.lean`) |
| Peak concurrent jobs (post-resumption) | 26 |
| Minimum `MemAvailable` at dispatch (post-resumption) | 127,427,108 KiB |

Peak single-job RSS occurred on `XXZ/SheetData/PlanePayment33.lean`. Across all 33,489 proof modules, only nine files emitted benign Lean warnings (eight unused section variables, two `simpa`-to-`simp` hints, and one `rwa` suggestion); specification warnings correspond strictly to the 132 public theorem `by sorry` slots.

### Six largest directories by CPU time

| Directory | Jobs | CPU seconds | Share of total | Peak RSS (GiB) |
| --- | ---: | ---: | ---: | ---: |
| `XXZ/Weft` | 12,932 | 288,062.18 | 43.8% | 15.25 |
| `XXZ/Concert` | 4,616 | 112,517.30 | 17.1% | 17.27 |
| `XXZ/Pigment` | 4,005 | 79,633.89 | 12.1% | 9.87 |
| `XXZ/Surf` | 3,542 | 77,017.01 | 11.7% | 6.17 |
| `XXZ/Atlas` | 1,646 | 41,889.28 | 6.4% | 23.30 |
| `XXZ/Chord` | 1,531 | 18,325.88 | 2.8% | 6.35 |

The full directory breakdown is recorded in [records/standard-jobs.tsv](records/standard-jobs.tsv), generated by [scripts/resources.py](../scripts/resources.py).

### Input identity and standalone packaging note

The archived verification run recorded input SHA-256 `8b3c32d847480ee5c38ca2b79275221a37882c63e5e9e586b0b55327168b74aa` over all 33,491 Lean files, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `scripts/verify.sh`, `scripts/check.py`, `scripts/surface.py`, `comparator.json`, and the pre-release `formalization.yaml` (using Python `Path` sort order with NUL-delimited UTF-8 relative paths and raw file bytes).

For this standalone release, subsequent edits were confined strictly to English documentation (`README.md`, `docs/*.md`, `docs/Guide.tex`), release metadata (`LICENSE`, `CITATION.cff`, `formalization.yaml`), `.gitignore`, and four non-audited generator script CLI paths (`scripts/loom.py`, `scripts/spindata.py`, `scripts/dots.py`, `scripts/sheet.py`). All Lean source files (both the 2,719 files in Git and the 30,772 files in the separate certificate archive), toolchain pins, `comparator.json`, and core verification scripts remain byte-for-byte unchanged. Because `formalization.yaml` was finalized with author, license, and public repository metadata after the archived run, re-running `scripts/verify.sh` on this release requires `--record` to write an updated combined input hash reflecting the finalized `formalization.yaml` while preserving identical theorem, declaration, and axiom checks.

## Reproducing the full Lean verification

1. **Prerequisites:** 64-bit Linux, Bash, Git, `elan`, GNU `time`, `util-linux` (`taskset`, `prlimit`), Python 3.10+, and `jsonschema` (plus `zstd` and `tar` to unpack the certificate archive). Because peak single-job RSS reaches 44.75 GiB and the scheduler reserves 40 GiB of headroom, at least 128 GiB RAM (256 GiB recommended for high parallelism) is required.
2. **Restore the 30,772 generated certificate Lean files** into the repository root from `square_xxz_generated_d09fa2c7a.tar.zst` (`1,741,313,726 bytes`, approx. `1.62 GiB` / `1.74 GB`, SHA-256 `e551a245419c9494da4411cfd7e1b74db4c1b6ecf18b9b802740aa87f51e632a`), archived on Zenodo at [`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691) (see [docs/Certificates.md](Certificates.md)).
3. **Fetch the pinned Mathlib cache and run a single parallel pass** from the repository root:

```sh
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export LC_ALL=C PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
unset LEAN_PATH
lake exe cache get
export VERIFY_JOBS=26
scripts/verify.sh --record
```

Adjust `VERIFY_JOBS` to be at most the number of available CPUs (pass `--record` when running with the finalized standalone `formalization.yaml`, then compare all theorem/axiom lines against [verified.txt](verified.txt)). No external solver, Python certificate generator, or serial re-run is required.

## Scope limitations

* This record covers verification by the standard Lean 4.36.0 kernel and in-toolchain environment comparison (`Lake.Check.compareAt` / `Lake.Check.checkAxioms`) only. No external kernel export or independent type-checker replay (such as `con-ron`) and no external registry review were performed for this 132-theorem release.
* The legacy `--palomar` helper branch in [scripts/check.py](../scripts/check.py#L303) is unused by the default standard-Lean path, contains an unmaintained `WORKER` reference, and points to a `docs/verified-palomar.txt` baseline that is not part of this release. It is left unchanged solely to preserve byte-for-byte identity of `scripts/check.py` with the archived verification run.

## Building the visual guide

[docs/Guide.tex](Guide.tex) compiles into a 14-page A4 PDF using pure `pdfLaTeX` (TeX Live 2023+ with `mathpazo`, `tgheros`, `lmodern`, `tikz`, `microtype`, `booktabs`, `tabularx`, `fancyhdr`, `hyperref`):

```sh
cd docs
pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape Guide.tex
pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape Guide.tex
```
