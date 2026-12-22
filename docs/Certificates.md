# Generated Integer Certificates and Archive Restoration

[README](../README.md) · [Theorem index](Theorems.md) · [Statement audit](Audit.md) · [Verification record](Verification.md)

All rational inequalities, matrix positive-semidefiniteness tests, integer identities, and interval bounds used in the proofs are verified directly inside Lean 4.36.0. External Python/C++ search routines only produce candidate integer tables encoded as Lean source files; no external numerical output is ever trusted as an axiom.

## The six generated certificate groups

To keep this Git repository compact, the **30,772 generated Lean certificate files** (totaling **4,584,184,518 bytes / 4.58 GB** uncompressed) are omitted from Git tracking (listed in [`.gitignore`](../.gitignore)) and distributed separately as a single `zstd`-compressed archive.

| Group | Generator scripts | Target Lean paths under `XXZ/` | Files | Uncompressed bytes | Group SHA-256 (prefix) | Role in the proof |
| --- | --- | --- | ---: | ---: | --- | --- |
| `prices` | [`cluster.py`](../scripts/cluster.py), [`prices/generate.py`](../scripts/prices/generate.py), [`prices/split.py`](../scripts/prices/split.py) | `ClusterInput.lean`, `Prices.lean`, `Exhaust.lean`, `Checks/` | 15 | 3,331,620 | `40b1491a06bb` | 12-site local pressure upper bounds and hard-square price inequalities |
| `strips` | [`sheet.py`](../scripts/sheet.py) | `SheetData/` | 132 | 6,329,533 | `fc546c77b3e4` | Width-1 and width-2 reflected-strip variational bounds |
| `frequency` | [`angles.py`](../scripts/angles.py), [`panels.py`](../scripts/panels.py), [`tiles.py`](../scripts/tiles.py) | `BandsSeeds.lean`, `Tiled/` | 914 | 333,249,929 | `d4e6764b0bf5` | Rational auxiliary-frequency intervals for reflection positivity |
| `moments` | [`dots.py`](../scripts/dots.py), [`measures.py`](../scripts/measures.py), [`traces.py`](../scripts/traces.py), [`atlas.py`](../scripts/atlas.py) | `TraceRules.lean`, `TraceVectors.lean`, `Measures/`, `Spatial/`, `Atlas/` | 1,750 | 166,661,739 | `6e81f50480de` | Spatial Gram pressure ceiling, local commutators, and Néel radius bound |
| `directions` | [`spindata.py`](../scripts/spindata.py), [`west.py`](../scripts/west.py), [`cohort.py`](../scripts/cohort.py), [`colors.py`](../scripts/colors.py), [`chords.py`](../scripts/chords.py) | `PrismX.lean`, `PrismZ.lean`, `SpinData/`, `Concert/`, `Pigment/`, `Chord/`, `Surf/` | 14,144 | 1,674,375,142 | `c70bc5a0b91d` | Anisotropy-interval certificates covering $[0.445, 1.2]$ across $\Delta = 1$ |
| `height` | [`border.py`](../scripts/border.py), [`loom.py`](../scripts/loom.py) | `Lace/`, `Weft/` | 13,817 | 2,400,236,555 | `a3031430a33a` | Height-9 reflected-strip variational bound certifying $C_\square > 1.273432$ |
| **Total** | | **21 paths across 6 groups** | **30,772** | **4,584,184,518** | | |

Full 64-digit SHA-256 digests for all six groups are recorded in [regenerated.txt](regenerated.txt) (file SHA-256 `985199fa011ef3e4dc12bfb4aaba66c3f1bd180071c3f51754ab76e079363d47`), where shared files `TraceRules.lean` and `TraceVectors.lean` are verified in both `moments` and `directions` and counted once in `moments`.

## Restoring the generated Lean payload

The 30,772 generated Lean files are not stored in this Git tree; they are archived on Zenodo ([`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691)):

* **Zenodo record:** [`https://doi.org/10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691) ([`https://zenodo.org/records/25539691`](https://zenodo.org/records/25539691))
* **Filename:** `square_xxz_generated_d09fa2c7a.tar.zst` (`1,741,313,726 bytes`, approx. `1.62 GiB` / `1.74 GB`)
* **SHA-256:** `e551a245419c9494da4411cfd7e1b74db4c1b6ecf18b9b802740aa87f51e632a`

Because the archive was packaged from the original development monorepo layout, its entries carry the two-component prefix `formalizations/square_xxz/XXZ/...`; after downloading `square_xxz_generated_d09fa2c7a.tar.zst` from Zenodo, verify its SHA-256 digest and extract with `--strip-components=2` to place all 30,772 files directly into `XXZ/` at the repository root:

```sh
echo "e551a245419c9494da4411cfd7e1b74db4c1b6ecf18b9b802740aa87f51e632a  square_xxz_generated_d09fa2c7a.tar.zst" | sha256sum -c -
zstd -dc square_xxz_generated_d09fa2c7a.tar.zst | tar -xf - --strip-components=2
```

On macOS, substitute `shasum -a 256 -c -` for `sha256sum -c -`.

## Optional byte-identical regeneration record

The repository includes the generator scripts under [scripts/](../scripts/) and the seven local integer candidate tables under [inputs/](../inputs/) (`inward.npz` and `plan445.npz` through `plan915.npz`, whose hashes are checked by [scripts/border.py](../scripts/border.py) and [scripts/west.py](../scripts/west.py)). Note that the broader 123-file upstream witness tree indexed in [records/certificate-inputs.sha256](records/certificate-inputs.sha256) (manifest SHA-256 `8dcb0b87b2ec6fda6b41640d03999e70147034cdf0d14feac377aa111af8c4cc`, comprising the development search scripts and intermediate `.npz` witnesses under `bm_onsite_s1s4_decisive/` and `square_heisenberg_neel/`) is not bundled in this Git repository or in `square_xxz_generated_d09fa2c7a.tar.zst`, as it is not needed to build or verify the Lean proofs. During pre-release validation on x86-64 Linux (GCC 13.3.0, Python 3.12.3, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0, mpmath 1.3.0, single CPU per group, 12 GiB virtual memory cap), [scripts/regenerate.py](../scripts/regenerate.py) regenerated all six groups into isolated directories from that archived 123-file witness tree and verified byte-for-byte agreement across all 30,772 files against [regenerated.txt](regenerated.txt):

| Group | Files | Bytes | Elapsed (m:s) | Peak RSS (KiB) |
| --- | ---: | ---: | ---: | ---: |
| `prices` | 15 | 3,331,620 | 0:04.81 | 224,404 |
| `strips` | 132 | 6,329,533 | 1:55.33 | 153,124 |
| `frequency` | 914 | 333,249,929 | 1:29.52 | 87,520 |
| `moments` | 1,750 | 166,661,739 | 1:50.48 | 1,350,744 |
| `directions` | 14,144 | 1,674,375,142 | 9:13.36 | 2,106,696 |
| `height` | 13,817 | 2,400,236,555 | 19:50.54 | 1,998,392 |

For `directions`, [scripts/colors.py](../scripts/colors.py#L878) selects canonical rotation representatives in enumeration order; the archived run compiled the witness C++ helper library for `SQUARE_INTEGER_LIBRARY` solely during candidate generation. Neither Lean nor `scripts/verify.sh` invokes any Python script or C++ library to verify the mathematical proofs.
