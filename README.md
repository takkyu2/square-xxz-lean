# Ground-State Phases, Optical Drude Weight, and the Zero-Magnetization Plateau in the Square-Lattice Spin-1/2 XXZ Model

[Zenodo (10.5281/zenodo.25539691)](https://doi.org/10.5281/zenodo.25539691) · [Specification](Challenge.lean) · [Proof entry point](Solution.lean) · [Theorem index (132)](docs/Theorems.md) · [Statement audit](docs/Audit.md) · [Verification record](docs/Verification.md) · [Certificate archive](docs/Certificates.md) · [Visual guide (TeX)](docs/Guide.tex) · [Citation](CITATION.cff)

This Lean 4.36.0 / Mathlib v4.36.0 formalization proves 132 public theorems, verified by the standard Lean kernel, establishing the infinite-volume ground-state phase structure, optical Drude weight, Néel order, and zero-magnetization plateau of interacting hard-core bosons (equivalently, the spin-1/2 XXZ model) on the two-dimensional square lattice. Along the repulsive zero-field line, the proofs bridge the entire anisotropy range continuously across the isotropic Heisenberg point without leaving any uncertified gap: uniform Bose-Einstein condensation and positive optical Drude weight hold on $0 \le \Delta < 1$, an $\mathbb S^2$ sphere of degenerate Néel states with squared radius $r_N^2 \ge 81/10000$ emerges at $\Delta = 1$, and checkerboard order $b_z \ge 1/2000$ together with a positive-width incompressible plateau holds throughout $\Delta > 1$. Near isotropy, the plateau half-width closes within $c d \le h_c/J \le 39\sqrt{d}$ as $d = \Delta - 1 \downarrow 0$, while in the strong-repulsion limit $K/t \to \infty$ its lower edge converges uniformly to the hard-square constant $C_\square \in (1.273432, 1.4241659)$, strictly above the one-dimensional stripe value $4/\pi$.

## Model and limit conventions

We consider a single hard-core boson orbital per site of $\mathbb Z^2$ (local Hilbert space $\mathbb C^2$, lattice constant and $\hbar$ set to $1$), with $b = |0\rangle\langle 1|$, $n = b^\dagger b$, and operators at distinct sites commuting. Counting each nearest-neighbor bond once, the Hamiltonian is

$$
H = -t \sum_{\langle i,j\rangle} (b_i^\dagger b_j + b_j^\dagger b_i)
    + K \sum_{\langle i,j\rangle} n_i n_j
    - \mu \sum_i n_i,
\qquad t > 0,\quad K, \mu \in \mathbb R .
$$

Setting $S_i^+ = b_i^\dagger$, $S_i^- = b_i$, $S_i^z = n_i - \tfrac12$, exchange $J = 2t$, anisotropy $\Delta = K/J$, and longitudinal field $h = \mu - 2K$ (dimensionless $u = h/J$), the particle-hole symmetric zero-field line is $h = 0$ ($\mu = 2K$). We write $P$ for the negative ground-state energy density (pressure) and $M = \sup_\omega \omega(b_0 + b_0^\dagger)$ over translation-invariant minimizing states $\omega$. For a general translation-invariant state $\omega$, the one-body condensate density $\rho_0$ and checkerboard Bragg intensity $b_z$ are defined as infima of double averages over nonempty finite windows (see [docs/Audit.md](docs/Audit.md)); in the parameter regimes stated below, the formalization proves that they coincide with the pointwise spatial limits $\rho_0 = \lim_{x\to\infty}\omega(b_0^\dagger b_x)$ and $b_z = \lim_{x\to\infty}(-1)^{x_1+x_2}\omega(S_0^z S_x^z)$.

* **Thermodynamic limit.** Ground states and grand-canonical Gibbs states are defined on the full Fock space of periodic square boxes of side length $\ell = L + 3$ ($L \in \mathbb N$). Pressure limits are taken through all integer side lengths $L \to \infty$, including odd tori.
* **Volume-first optical Drude weight.** In [`Optical`](Challenge.lean#L155), at each fixed imaginary frequency $\nu > 0$, the finite-box Kubo kernel is sent to its infinite-volume limit along all integer sides $L \to \infty$ uniformly over all normalized ground vectors before taking $\nu \downarrow 0$. The Boolean axis label `false` denotes the $x$ axis and `true` denotes the $y$ axis.
* **Cooling limits.** Thermal pressure is obtained by taking $L \to \infty$ through all integers at fixed $\beta > 0$ before sending $\beta \to \infty$. State cooling theorems cover both the product-order simultaneous limit $(\beta, L) \to (\infty, \infty)$ and the iterated box-first cooling limit.

## Summary of verified results

All 132 public declarations live in the `SquareXXZ` namespace. Unless noted otherwise, "minimizers" refers to one-cell translation-invariant states minimizing the energy density.

| Parameter regime | Verified conclusion | Key theorems |
| --- | --- | --- |
| All couplings | Finite-box ground states and bulk accumulation points exist, the variational pressure limit holds along all integer sides, and every periodic-box limit minimizes the energy density. | [`nonvacuity`](Challenge.lean#L363) · [`thermodynamic`](Challenge.lean#L366) · [`periodic`](Challenge.lean#L370) |
| Easy plane ($-1 < \Delta < 1$) | All minimizers agree on particle-number-conserving observables and satisfy $\lim_{x\to\infty}\omega(b_0^\dagger b_x) = M^2/4$. The minimizer is unique when $M = 0$, while for $M > 0$ extreme states form a $U(1)$ circle of radius $M/2$ with a unique mixture law, and grand-canonical Gibbs states cool to the symmetric minimizer. | [`plane_neutral`](Challenge.lean#L604) · [`plane_cooling`](Challenge.lean#L608) · [`plane_circle`](Challenge.lean#L612) · [`plane_coherence`](Challenge.lean#L620) |
| Ordered easy plane ($M > 0$) | The ordered set is open in all three parameters $(t, K, \mu)$. In the $x$-polarized pure state, orthogonal ($S^y$) correlations decay as $O(\exp[-10^{-5}\{\log(e+s)\}^{3/5}])$ in space and imaginary time, and every minimizer has strictly positive isotropic optical Drude weight $D_x = D_y > 0$. | [`plane_continuity`](Challenge.lean#L879) · [`ordered_decay`](Challenge.lean#L869) · [`ordered_optical`](Challenge.lean#L874) |
| XY slice ($K = 0,\ -4t < \mu < 4t$) | The equation of state is a strictly increasing bijection onto all densities $0 < \rho < 1$, and every point admits a two-sided neighborhood in $K$ contained in the open ordered set. | [`xy_equation`](Challenge.lean#L410) · [`ordered_region`](Challenge.lean#L939) |
| Repulsive easy plane ($0 \le \Delta < 1,\ u = 0$) | Every minimizer satisfies the uniform lower bounds $\rho_0 \ge 1/1000$ and $D_x = D_y \ge t/1000$. | [`repulsive_plane`](Challenge.lean#L934) |
| Isotropic Heisenberg point ($\Delta = 1,\ u = 0$) | Every periodic minimizer is a unique Borel mixture over an $\mathbb S^2$ sphere of degenerate Néel states with spatial and imaginary-time clustering and squared radius $\rho_0 + b_z = r_N^2 \ge 81/10000$. | [`neel_sphere`](Challenge.lean#L667) · [`neel_time_cluster`](Challenge.lean#L681) · [`neel_lower`](Challenge.lean#L901) |
| Nonzero-field isotropic face ($\Delta = 1,\ u \ne 0$) | Minimizers obey the same $U(1)$ orbit classification as on the easy plane, and on a punctured half-neighborhood of $(\Delta = 1, u = 0)$ with $\Delta \le 1$, every minimizer satisfies $\rho_0 > 1/200$ and $D_x = D_y > 0$. | [`phase_law`](Challenge.lean#L656) · [`isotropic_neighborhood`](Challenge.lean#L904) |
| Easy axis ($\Delta > 1,\ u = 0$) | Every minimizer satisfies $b_z \ge 1/2000$ and $\rho_0 = 0$; an incompressible zero-magnetization plateau opens with positive half-width $h_c > 0$, a finite-box charge gap on even periodicities $2R \mid (L+3)$, and exponential low-temperature density concentration. | [`axis_disjoint`](Challenge.lean#L727) · [`checkerboard_order`](Challenge.lean#L922) · [`axis_plateau`](Challenge.lean#L946) |
| Near isotropy ($d = \Delta - 1 \downarrow 0$) | The plateau half-width obeys the uniform two-sided closing corridor $c d \le h_c/J \le 39\sqrt{d}$ for constants $c, \varepsilon > 0$ and all $0 < d < \varepsilon$. | [`width_linear`](Challenge.lean#L957) |
| Strong repulsion ($K/t \to \infty$) | The lower plateau edge $\mu_c/t = (2K - h_c)/t$ converges uniformly to the hard-square constant $C_\square$, with $4/\pi < 1.273432 < C_\square < 1.4241659$. | [`edge_limit`](Challenge.lean#L750) · [`hard_square_strict`](Challenge.lean#L953) |

Here $h_c$ is the maximal plateau half-width defined in [`width`](Challenge.lean#L188), characterized by $P(2K + h) = P(2K) + h/2 \iff |h| \le h_c$. On odd tori, half filling is half-integral and [`odd_torus`](Challenge.lean#L438) proves that no positive center charge gap can hold. The formalization does not assert condensation at every nonsaturated easy-plane point, nor does it identify the exact critical exponent of $h_c$ as $\Delta \downarrow 1$.

## Repository layout and generated certificate archive

The complete Lean proof comprises **33,490 buildable modules** (including **30,772 generated integer-certificate Lean files** totaling **4,584,184,518 bytes / 4.58 GB** uncompressed) plus the interface-audit driver [scripts/Interface.lean](scripts/Interface.lean) (33,491 Lean files / verification jobs in total). To stay well within Git hosting limits, this Git repository contains the **2,718 handwritten Lean modules** (`Challenge.lean`, `Solution.lean`, `Axioms.lean`, `XY/`, and the handwritten core under `XXZ/`) together with `scripts/Interface.lean` (**2,719 Lean source files in Git**), the `inputs/` witness tables (`51 MiB`), the verification and regeneration scripts under `scripts/`, and the documentation and archived verification records under `docs/`.

The 30,772 generated Lean certificate files are not stored in this Git tree; they are archived on Zenodo ([`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691)) as the compressed archive `square_xxz_generated_d09fa2c7a.tar.zst` (`1,741,313,726 bytes`, approx. `1.62 GiB` / `1.74 GB`, SHA-256 `e551a245419c9494da4411cfd7e1b74db4c1b6ecf18b9b802740aa87f51e632a`), covering the six certificate groups (`prices`, `strips`, `frequency`, `moments`, `directions`, `height`) documented in [docs/Certificates.md](docs/Certificates.md). **Downloading and unpacking that companion archive into the repository root is required before running a full Lean build or `scripts/verify.sh`.** All 30,772 generated files are pure Lean source checked directly by the Lean kernel; no external numerical solver is called during proof verification.

## Verification summary

* **Independent specification boundary.** [Challenge.lean](Challenge.lean) imports only `Mathlib` and leaves exactly one `by sorry` placeholder at each of the 132 public theorem declarations. [Solution.lean](Solution.lean) imports `Mathlib` and [XXZ/Results.lean](XXZ/Results.lean), never importing `Challenge.lean`, and all proofs are complete with zero `sorry` and zero `native_decide`.
* **Standard Lean 4.36.0 kernel run.** On a 32-vCPU / 256 GiB Linux workstation with the full 33,490-module tree present, `scripts/verify.sh` completed all **33,491 jobs** (33,490 modules plus [scripts/Interface.lean](scripts/Interface.lean)) with exit code 0 (31,414 jobs retained and 2,077 completed upon resumption after a VM preemption; total 182.68 CPU-hours, peak single-job RSS 44.75 GiB).
* **Axiom and interface audit.** `Lake.Check.compareAt` verified exact type agreement for all 132 targets, and `Lake.Check.checkAxioms` together with [Axioms.lean](Axioms.lean) audited **89,572 declarations** (all public theorems and supporting lemmas), confirming dependence exclusively on `[propext, Classical.choice, Quot.sound]`. See [docs/Verification.md](docs/Verification.md) and [docs/verified.txt](docs/verified.txt).
* **Scope of verification.** No external kernel export or independent checker replay (such as `con-ron`) and no external registry review were performed for this 132-theorem set.

Once the generated certificate archive has been unpacked and the pinned Mathlib cache fetched (`lake exe cache get`), a full single-pass parallel verification on Linux is invoked via:

```sh
VERIFY_JOBS=26 scripts/verify.sh --record
```

Pass `--record` because `formalization.yaml` was finalized with release metadata after the archived baseline run (so the combined `Sources SHA256` line updates while all Lean source files and theorem/axiom outputs remain identical; compare all non-hash lines against [docs/verified.txt](docs/verified.txt)). Adjust `VERIFY_JOBS` to match the available CPU cores and memory (see [docs/Verification.md](docs/Verification.md) for memory reservation and `taskset` details).

## Documentation map

* [docs/Theorems.md](docs/Theorems.md): Ordered index of all 132 public theorems with links to `Challenge.lean`, `XXZ/Results.lean`, `Solution.lean`, and `Axioms.lean`.
* [docs/Audit.md](docs/Audit.md): Physical definitions, quantifier conventions, limit orders, and scope boundaries.
* [docs/Verification.md](docs/Verification.md): Archived standard Lean 4.36.0 verification record, resource measurements, and reproduction instructions.
* [docs/Certificates.md](docs/Certificates.md): Inventory of the six generated certificate groups (30,772 files, 4.58 GB), SHA-256 digests, and archive restoration steps.
* [docs/Guide.tex](docs/Guide.tex): Self-contained 14-page LaTeX visual guide to the proof architecture (`pdflatex -no-shell-escape Guide.tex`, two passes in `docs/`).

## Provenance and licensing

This standalone Lean 4.36.0 repository is archived on Zenodo at [`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691) (together with the generated Lean certificate archive), authored and maintained by Kou Misaki (Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066)), and released under the [Apache License 2.0](LICENSE). Under the author's research direction and specification review, the formal proofs, certificate converters, and verification scripts were developed with OpenAI Codex on Lean 4.36.0 and Mathlib v4.36.0. The in-tree `XY/` library adapts the companion square-lattice $K = 0$ formalization ([`takkyu2/square-xy-bec-lean`](https://github.com/takkyu2/square-xy-bec-lean), `PALOMAR-2026-12-19-000307`, which applies solely to that earlier $K = 0$ project), and [XXZ/CompletionC.lean](XXZ/CompletionC.lean#L17) adapts the positive block-completion pattern from [`takkyu2/honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean). Citation metadata is provided in [CITATION.cff](CITATION.cff), and machine-readable project metadata in [formalization.yaml](formalization.yaml) follows the `formalization.yaml` v0.4 schema (written in the JSON subset of YAML so both YAML parsers and `scripts/surface.py` read it directly).
