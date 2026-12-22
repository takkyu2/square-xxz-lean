# Statement and Scope Audit

[README](../README.md) · [Theorem index](Theorems.md) · [Verification record](Verification.md) · [Certificate archive](Certificates.md)

This document audits the physical definitions, quantifiers, limit orders, and scope boundaries of all 132 public declarations in [Challenge.lean](../Challenge.lean). Final formal types are governed strictly by [Challenge.lean](../Challenge.lean).

## 1. Finite boxes, Hamiltonian, and variational states

On each finite periodic square torus of side length $\ell = L + 3$ ($L \in \mathbb N$, including $L = 0$) and volume $V = \ell^2$, [`Site L`](../Challenge.lean#L24) is the product of two cyclic groups, `Config X` is the set of occupancy configurations $X \to \{\mathrm{false}, \mathrm{true}\}$, and `Wave X` is the full Fock space of complex amplitudes. Creation and annihilation operators are encoded by `ladder i true` and `ladder i false`, with number operator `hop i i` $= n_i$.

The [finite-box Hamiltonian](../Challenge.lean#L110) counts each positive horizontal and vertical bond once per site, adding both hopping directions, the nearest-neighbor density interaction $K n_i n_j$, and the chemical-potential term $-\mu n_i$. `Ground` compares a normalized state against all normalized vectors in the full Fock space (allowing arbitrary superpositions within degenerate ground spaces), while [`gibbs`](../Challenge.lean#L127) is the normalized grand-canonical trace $\mathrm{Tr}(e^{-\beta H} \cdot) / \mathrm{Tr}(e^{-\beta H})$.

Under the Matsubara-Matsuda mapping $S^+ = b^\dagger$, $S^- = b$, $S^z = n - \tfrac12$, with $J = 2t$:

$$
H = \sum_{\langle i,j\rangle} \bigl[-J(S_i^x S_j^x + S_i^y S_j^y) + K S_i^z S_j^z\bigr]
    - (\mu - 2K)\sum_i S_i^z + \frac{K - \mu}{2} V .
$$

On the infinite lattice and on even tori, flipping $S^x, S^y$ on one sublattice changes the transverse sign to $+J$; because odd tori are non-bipartite, all integer-side limits are formulated directly in the periodic hard-core boson representation.

In the infinite volume, a state is a functional on finite local words. [`Local`](../Challenge.lean#L72) requires every finite-support restriction to lie in the closed convex hull of normalized vector states, `TI` imposes full lattice translation invariance, `Minimizes` requires minimal energy density over all `TI` states, and `Extremal` denotes extremality within that convex minimizing set.

| Concept | Formal quantification | Main theorems |
| --- | --- | --- |
| [`Bulk`](../Challenge.lean#L123) | Limit of expectations on all local words along a diverging sequence of periodic boxes with arbitrary normalized ground vectors | [Existence](../Challenge.lean#L363) and [one-cell minimizing property](../Challenge.lean#L370) for $t > 0$ |
| [`pressure`](../Challenge.lean#L142) | Supremum of negative energy density over all `TI` states | [Convergence along all integer sides and attainment](../Challenge.lean#L366) |
| [`PeriodicMin`](../Challenge.lean#L277) | Local infinite-volume state periodic with period $\ell$ whose cell average satisfies `Minimizes` | [One-cell invariance on the easy plane and nonzero-field isotropic face](../Challenge.lean#L664); [$\mathbb S^2$ Néel sphere mixture at the isotropic center](../Challenge.lean#L667) |

## 2. State classification, condensation, and cooling

Write $J = 2t$, $\Delta = K/J$, and $u = (\mu - 2K)/J$ with $t > 0$. The maximal transverse polarization $M$ is the supremum of $\omega(b_0 + b_0^\dagger)$ over all `Minimizes` states, attained at an extreme state by [`maximal_order`](../Challenge.lean#L392). The condensate density `condensate` ($\rho_0$) and checkerboard Bragg weight `bz` ($b_z$) are defined via infima of double averages over all nonempty finite windows, with staggered observable

$$
(-1)^{x_1 + x_2 + y_1 + y_2}\,\omega\bigl((n_x - \tfrac12)(n_y - \tfrac12)\bigr) .
$$

Theorem [`spatial_averages`](../Challenge.lean#L459) identifies both infima with their growing-square window limits.

Throughout the open easy plane $|\Delta| < 1$ and the nonzero-field isotropic boundary $\Delta = 1, u \ne 0$, the [easy-plane theorems](../Challenge.lean#L604) and [boundary theorems](../Challenge.lean#L637) prove that all minimizers agree on every particle-number-conserving (charge-neutral) word. When $M = 0$, the minimizer is unique; when $M > 0$, extreme minimizers are parameterized bijectively by the circle $|\omega(b_0)| = M/2$ under the $U(1)$ rotation `numberRotation`. By [`phase_law`](../Challenge.lean#L656), every minimizer is a Borel mixture over this single orbit, with a unique probability measure when $M > 0$, and every minimizer satisfies the pointwise cofinite limit

$$
\lim_{x\to\infty}\omega(b_0^\dagger b_x) = \mathrm{condensate}(\omega) = M^2 / 4 .
$$

Joint three-parameter continuity of $M$ holds on the easy plane ([`plane_continuity`](../Challenge.lean#L879)) and extends up to the antiferromagnetic isotropic face $-1 < \Delta \le 1$ ([`boundary_continuity`](../Challenge.lean#L886)). Grand-canonical Gibbs cooling ([`plane_cooling`](../Challenge.lean#L608), [`isotropic_cooling`](../Challenge.lean#L641)) converges to the unique symmetric minimizer both in the simultaneous product limit $(\beta, L) \to (\infty, \infty)$ and in the box-first iterated limit, while fixed-temperature thermal pressure is proved separately in [`thermal_pressure`](../Challenge.lean#L684).

## 3. Imaginary-time dynamics and optical Drude weight

[`Euclidean`](../Challenge.lean#L332) specifies a bounded imaginary-time two-point correlation table on all local words $A, B$ and $s \ge 0$ with initial value $\omega(AB)$ and zero auxiliary transverse field. Uniqueness is established in [`euclidean_unique`](../Challenge.lean#L675), with clustering proved for maximally polarized easy-plane states ([`maximal_time_cluster`](../Challenge.lean#L678)) and every direction on the Néel sphere ([`neel_time_cluster`](../Challenge.lean#L681)).

Whenever $M > 0$ on the easy plane or nonzero-field isotropic face, [`ordered_decay`](../Challenge.lean#L869) controls the orthogonal operator $W = i(b - b^\dagger)$ in the $x$-polarized pure state ($\omega(b_0 + b_0^\dagger) = M$) at spatial displacement $x \in \mathbb Z^2$ (with lattice $\ell^\infty$ norm $\|x\|_\infty = \max(|x_1|, |x_2|)$) and imaginary time $s \ge 0$:

$$
|\mathrm{spatialW}(\omega, x)| \le C \exp\Bigl[-10^{-5}\{\log(e + \|x\|_\infty)\}^{3/5}\Bigr], \qquad |\mathrm{temporalW}(F, s)| \le C \exp\Bigl[-10^{-5}\{\log(e + s)\}^{3/5}\Bigr] .
$$

This stretched-logarithmic bound decays faster than any inverse power of $\log(e + \|x\|_\infty)$ (respectively, $\log(e + s)$), though it does not assert an inverse-power rate in $\|x\|_\infty$ or $s$ itself and applies specifically to the phase-aligned pure state rather than unaligned mixtures.

In [`kubo` and `Optical`](../Challenge.lean#L149), for a normalized ground vector $\psi$ with $A = H - E_\psi I$, $B_a = \sum_x b_x^\dagger b_{x + e_a}$, and $J_a = it(B_a - B_a^\dagger)$, the positive-frequency Kubo kernel is

$$
k_{L,a}(\nu, \psi) = \frac{2t\,\mathrm{Re}\langle\psi, B_a\psi\rangle - 2\,\mathrm{Re}\langle J_a\psi, A(A^2 + \nu^2 I)^{-1} J_a\psi\rangle}{V} .
$$

The predicate `Optical` requires that for each fixed $\nu > 0$, $k_{L,a}(\nu, \psi)$ converges to $k_a(\nu)$ as $L \to \infty$ through all integers uniformly over all ground vectors $\psi$, and then defines $D_a = \lim_{\nu \downarrow 0} k_a(\nu)$. Theorems [`response_bounds`](../Challenge.lean#L405), [`plane_optical`](../Challenge.lean#L616), [`isotropic_optical`](../Challenge.lean#L649), and [`ordered_optical`](../Challenge.lean#L874) establish existence, uniqueness, isotropy ($D_x = D_y$), and strict positivity $0 < D_a \le 2t G(\omega)$ on ordered points.

### Compatibility with the $K = 0$ XY specification

The in-tree `XY/` library adapts the companion square-lattice hard-core Bose gas formalization ([`takkyu2/square-xy-bec-lean`](https://github.com/takkyu2/square-xy-bec-lean), `PALOMAR-2026-12-19-000307`), and [XXZ/CompletionC.lean](../XXZ/CompletionC.lean#L17) adapts the reflection block-completion pattern from [`takkyu2/honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean); no external Lean package other than Mathlib is imported at build time. At $K = 0$, [`zero_H` through `zero_gibbs`](../XXZ/Base.lean#L20), [`zero_kubo`](../XXZ/Base.lean#L51), [`zero_optical`](../XXZ/Base.lean#L55), and [`zero_drude`](../XXZ/Base.lean#L59) prove exact equality between the $K = 0$ specialization of `SquareXXZ` and the in-tree `XY` observables and limit predicates. Note that the docstring of `condensate` in [Challenge.lean](../Challenge.lean#L96) (reused byte-for-byte from [XY/Model.lean](../XY/Model.lean#L181) to preserve the archived Lean source digest) still mentions the `XY.bec_bulk` theorem name from [XY/Band.lean](../XY/Band.lean#L84); in the `SquareXXZ` public interface, the corresponding spatial-limit theorems are [`spatial_averages`](../Challenge.lean#L459), [`xy_order`](../Challenge.lean#L423), [`plane_coherence`](../Challenge.lean#L620), [`isotropic_coherence`](../Challenge.lean#L653), and [`center_condensation`](../Challenge.lean#L530).

## 4. Open ordered phase and isotropic Néel sphere

Theorem [`ordered_region`](../Challenge.lean#L939) certifies that the three-parameter open set `ordered` ($M > 0$ in the easy plane) contains:

1. a two-sided neighborhood in $K$ around every nonsaturated XY point $K = 0, -4t < \mu < 4t$ (where [`xy_equation`](../Challenge.lean#L410) realizes every density $\rho \in (0, 1)$ bijectively);
2. the entire repulsive zero-field segment $0 \le \Delta < 1, u = 0$, with uniform floors $\rho_0 \ge 1/1000$ and $D_a \ge t/1000$ ([`repulsive_plane`](../Challenge.lean#L934));
3. a scale-invariant corner $1 - \varepsilon < \Delta < 1, -\varepsilon < u < \varepsilon$ adjacent to isotropy, extended in [`isotropic_neighborhood`](../Challenge.lean#L904) to the nonzero-field isotropic face with $M > 4/25$, $\rho_0 > 1/200$, and $D_a > 0$.

At the isotropic center $\Delta = 1, u = 0$, [`neel_sphere`](../Challenge.lean#L667) constructs a continuous embedding $F$ of $\mathbb S^2 = \{(z, q) \in \mathbb C \times \mathbb R : |z|^2 + q^2 = 1\}$ via [`spinOrbit`](../Challenge.lean#L290) such that, with $r_N = M/2$,

$$
F(z, q)(b_x) = r_N z, \qquad (-1)^{x_1 + x_2}\bigl(F(z, q)(n_x) - \tfrac12\bigr) = r_N q .
$$

Theorem [`neel_lower`](../Challenge.lean#L901) proves $r_N^2 \ge 81/10000$, ensuring distinct one-point expectations across $\mathbb S^2$ and a unique Borel mixture law for every periodic minimizer. For one-cell minimizers, [`neel_sum_rule`](../Challenge.lean#L721) gives $\rho_0 + b_z = r_N^2$ without constraining either term individually.

## 5. Easy-axis checkerboard order, charge gap, and plateau width

Throughout $\Delta > 1$ at zero field ($u = 0$), [`checkerboard_order`](../Challenge.lean#L922) proves $b_z \ge 1/2000$ for every one-cell minimizer by certifying nine adjacent anisotropy intervals across $1 < \Delta \le 6/5$ and joining them to $\Delta \ge 6/5$. Transverse order vanishes identically ([`axis_disjoint`](../Challenge.lean#L727)), and [`axis_endpoint`](../Challenge.lean#L925) proves $b_z \to r_N^2$ as $\Delta \downarrow 1$.

[`ChargeGap`](../Challenge.lean#L183) compares every normalized $n$-particle state against the unconstrained full-Fock minimum $E_0 = -V P_L(2K)$:

$$
\langle H(t, K, 2K) \rangle - E_0 \ge a\,|n - V/2| .
$$

By [`charge_test`](../Challenge.lean#L444), this condition is equivalent to linearity of the finite-box center pressure; it does not assert a spectral gap within the neutral sector. For every fixed $t > 0, K > 2t$, [`axis_plateau`](../Challenge.lean#L946) establishes $h_c > 0$ and produces constants $0 < a \le h_c$, $c, C, b > 0$, and integers $R > 0, N$ such that:

* on every finite torus with $L \ge N$ and $2R \mid (L + 3)$, `ChargeGap` holds with slope $a$, and for all $\beta \ge b, |h| \le a$, $0 \le P_{\beta, L}(2K + h) - P_{\beta, L}(2K) - h/2 \le C e^{-c\beta}$ with independent thresholds in $L$ and $\beta$;
* for the all-integer-side thermal pressure, every supporting tangent slope ([`HeatTangent`](../Challenge.lean#L343)) at $\beta \ge b, |h| < a$ obeys $(a - |h|)|\rho - 1/2| \le C e^{-c\beta}$.

On odd tori, [`odd_torus`](../Challenge.lean#L438) proves that no positive `ChargeGap` exists. For $K \ge 128t$, [`strong_plateau`](../Challenge.lean#L737) and [`strong_tangent`](../Challenge.lean#L743) hold across all even side lengths and throughout the full maximal plateau interior. Near isotropy, [`width_linear`](../Challenge.lean#L957) proves the unconditional two-sided corridor $c d \le h_c/J \le 39\sqrt{d}$ for $0 < d = \Delta - 1 < \varepsilon$.

## 6. Strong-repulsion hard-square limit

[`HardSquare`](../Challenge.lean#L223) restricts states to configurations with zero nearest-neighbor double occupancy; `Csquare` ($C_\square$) is the supremum of the kinetic-to-hole-deficit ratio over positive-deficit hard-square states. Theorems [`hard_square`](../Challenge.lean#L472), [`edge_charge`](../Challenge.lean#L747), and [`edge_limit`](../Challenge.lean#L750) prove uniform convergence $\mu_c / t = (2K - h_c)/t \to C_\square$ as $K/t \to \infty$, and [`hard_square_strict`](../Challenge.lean#L953) certifies the strict rational bounds

$$
4/\pi < 1.273432 < C_\square < 1.4241659 ,
$$

combining a height-nine reflected-strip variational certificate with a finite integer-price upper bound ([`hard_square_upper`](../Challenge.lean#L483)).

## 7. Verification boundary and scope limitations

* [Challenge.lean](../Challenge.lean) imports only `Mathlib`; [Solution.lean](../Solution.lean) imports `Mathlib` and [XXZ/Results.lean](../XXZ/Results.lean) and never imports `Challenge.lean`.
* [scripts/surface.py](../scripts/surface.py) checks byte-for-byte model agreement between `Challenge.lean` and the internal model files, theorem type and order alignment across `Solution.lean`, `Axioms.lean`, and `comparator.json`, absence of forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, etc.), and schema compliance of `formalization.yaml`.
* All certificate inequalities are verified directly inside Lean's standard kernel (`decide +kernel` and exact rational arithmetic); no external optimizer, floating-point error model, or unverified literature theorem is assumed.
* Standard Lean kernel verification and in-toolchain environment comparison (`Lake.Check.compareAt`, `Lake.Check.checkAxioms`) do not include independent external kernel replay (e.g., `con-ron`) or external peer/registry review.
