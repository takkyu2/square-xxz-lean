# Public Theorem Index

All 132 public theorems are listed in the exact order of [comparator.json](../comparator.json) under the `SquareXXZ` namespace. Each theorem name links to its independent specification in [Challenge.lean](../Challenge.lean); the proof links point to the internal theorem in [XXZ/Results.lean](../XXZ/Results.lean), the interface instantiation in [Solution.lean](../Solution.lean), and the axiom query in [Axioms.lean](../Axioms.lean). See [Audit.md](Audit.md) for physical conventions and [Verification.md](Verification.md) for verification records.

Throughout, $\Delta = K/(2t)$ and $u = (\mu - 2K)/(2t)$, so $u = 0$ ($\mu = 2K$) is the zero-field center, $|\Delta| < 1$ is the open easy plane, and $|\Delta| \le 1$ is the closed easy plane. Optical Drude weights take all integer box sides $L \to \infty$ at fixed $\nu > 0$ before sending $\nu \downarrow 0$.

[Back to README](../README.md)

## Ground states, pressure, and optical kernel

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 1 | [`nonvacuity`](../Challenge.lean#L363) | Existence of finite-box full-Fock ground states and bulk accumulation points | [Proof](../XXZ/Results.lean#L221) · [Link](../Solution.lean#L357) · [Axioms](../Axioms.lean#L7) |
| 2 | [`thermodynamic`](../Challenge.lean#L366) | Pressure limit along all integer sides and attainment of the variational minimum | [Proof](../XXZ/Results.lean#L226) · [Link](../Solution.lean#L362) · [Axioms](../Axioms.lean#L8) |
| 3 | [`periodic`](../Challenge.lean#L370) | Every bulk accumulation point of periodic-box ground states is translation-invariant and minimizing | [Proof](../XXZ/Results.lean#L232) · [Link](../Solution.lean#L368) · [Axioms](../Axioms.lean#L9) |
| 4 | [`thermal`](../Challenge.lean#L372) | Grand-canonical Gibbs energy-density error bound and cooling accumulation points | [Proof](../XXZ/Results.lean#L236) · [Link](../Solution.lean#L372) · [Axioms](../Axioms.lean#L10) |
| 5 | [`particle_hole`](../Challenge.lean#L380) | Particle-hole involution and exact half filling on finite boxes at the symmetric field | [Proof](../XXZ/Results.lean#L248) · [Link](../Solution.lean#L382) · [Axioms](../Axioms.lean#L11) |
| 6 | [`interior`](../Challenge.lean#L383) | Strict interiority of finite-box and bulk densities inside the nonsaturated band | [Proof](../XXZ/Results.lean#L253) · [Link](../Solution.lean#L387) · [Axioms](../Axioms.lean#L12) |
| 7 | [`strong_attraction`](../Challenge.lean#L386) | Exact pressure formula on the strongly attractive side $\Delta \le -1$ | [Proof](../XXZ/Results.lean#L259) · [Link](../Solution.lean#L392) · [Axioms](../Axioms.lean#L13) |
| 8 | [`saturated_region`](../Challenge.lean#L388) | Uniqueness, Gibbs cooling, and vanishing optical Drude weight in the saturated region | [Proof](../XXZ/Results.lean#L263) · [Link](../Solution.lean#L396) · [Axioms](../Axioms.lean#L14) |
| 9 | [`maximal_order`](../Challenge.lean#L392) | Attainment of maximal transverse magnetization $M$ at an extreme minimizer and its condensate density | [Proof](../XXZ/Results.lean#L276) · [Link](../Solution.lean#L402) · [Axioms](../Axioms.lean#L15) |
| 10 | [`coupling_limits`](../Challenge.lean#L397) | Joint continuity of pressure and upper semicontinuity of maximal transverse magnetization | [Proof](../XXZ/Results.lean#L284) · [Link](../Solution.lean#L409) · [Axioms](../Axioms.lean#L16) |
| 11 | [`phase_action`](../Challenge.lean#L401) | Action of $U(1)$ particle-number rotations on extreme minimizers and one-point amplitudes | [Proof](../XXZ/Results.lean#L289) · [Link](../Solution.lean#L414) · [Axioms](../Axioms.lean#L17) |
| 12 | [`response_bounds`](../Challenge.lean#L405) | Isotropy and bounds for the finite-box Kubo kernel and uniqueness of the optical limit | [Proof](../XXZ/Results.lean#L300) · [Link](../Solution.lean#L419) · [Axioms](../Axioms.lean#L18) |

## XY slice ($K = 0$) across all densities

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 13 | [`xy_equation`](../Challenge.lean#L410) | Equation of state on the XY slice realizing every density in $(0, 1)$ | [Proof](../XXZ/Results.lean#L309) · [Link](../Solution.lean#L426) · [Axioms](../Axioms.lean#L19) |
| 14 | [`xy_neutral`](../Challenge.lean#L415) | Charge-neutral agreement on the XY slice and uniform convergence over all ground states | [Proof](../XXZ/Results.lean#L316) · [Link](../Solution.lean#L433) · [Axioms](../Axioms.lean#L20) |
| 15 | [`xy_cooling`](../Challenge.lean#L419) | Grand-canonical Gibbs cooling across the XY slice | [Proof](../XXZ/Results.lean#L327) · [Link](../Solution.lean#L439) · [Axioms](../Axioms.lean#L21) |
| 16 | [`xy_order`](../Challenge.lean#L423) | Pointwise one-body condensate limit and extreme-state $U(1)$ circle on the XY band | [Proof](../XXZ/Results.lean#L336) · [Link](../Solution.lean#L445) · [Axioms](../Axioms.lean#L22) |
| 17 | [`xy_optical`](../Challenge.lean#L428) | Strictly positive isotropic optical Drude weight across the nonsaturated XY band | [Proof](../XXZ/Results.lean#L346) · [Link](../Solution.lean#L452) · [Axioms](../Axioms.lean#L23) |
| 18 | [`saturation`](../Challenge.lean#L434) | Normalized optical Drude weight limit at both saturation edges of the XY band | [Proof](../XXZ/Results.lean#L354) · [Link](../Solution.lean#L460) · [Axioms](../Axioms.lean#L24) |

## Charge gap, plateau structure, and hard-square limit

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 19 | [`odd_torus`](../Challenge.lean#L438) | Distinct-particle-number ground states on odd tori and absence of a positive center charge gap | [Proof](../XXZ/Results.lean#L364) · [Link](../Solution.lean#L465) · [Axioms](../Axioms.lean#L25) |
| 20 | [`charge_test`](../Challenge.lean#L444) | Equivalence between finite-box charge gap and linearity of the center pressure | [Proof](../XXZ/Results.lean#L375) · [Link](../Solution.lean#L473) · [Axioms](../Axioms.lean#L26) |
| 21 | [`plateau_properties`](../Challenge.lean#L447) | Half filling, vanishing transverse order, and pressure derivative inside the plateau | [Proof](../XXZ/Results.lean#L380) · [Link](../Solution.lean#L478) · [Axioms](../Axioms.lean#L27) |
| 22 | [`bulk_optical_profile`](../Challenge.lean#L451) | Common optical-kernel limit along sequences sharing a neutral local limit | [Proof](../XXZ/Results.lean#L387) · [Link](../Solution.lean#L484) · [Axioms](../Axioms.lean#L28) |
| 23 | [`spatial_averages`](../Challenge.lean#L459) | Convergence of growing-square averages for condensate density and checkerboard weight | [Proof](../XXZ/Results.lean#L396) · [Link](../Solution.lean#L493) · [Axioms](../Axioms.lean#L29) |
| 24 | [`maximal_condensation`](../Challenge.lean#L463) | Equality between $M^2/4$ and the supremum of condensate density over minimizers | [Proof](../XXZ/Results.lean#L403) · [Link](../Solution.lean#L499) · [Axioms](../Axioms.lean#L30) |
| 25 | [`plateau_exact`](../Challenge.lean#L467) | Exact characterization of $|h| \le h_c$, energetic cost off half filling, and zero compressibility | [Proof](../XXZ/Results.lean#L410) · [Link](../Solution.lean#L505) · [Axioms](../Axioms.lean#L31) |
| 26 | [`hard_square`](../Challenge.lean#L472) | Hard-square pressure limit and variational characterization of the kinetic-to-deficit constant $C_\square$ | [Proof](../XXZ/Results.lean#L417) · [Link](../Solution.lean#L512) · [Axioms](../Axioms.lean#L32) |
| 27 | [`edge_lower`](../Challenge.lean#L478) | Asymptotic lower bound on the physical lower plateau edge $\mu_c/t$ | [Proof](../XXZ/Results.lean#L430) · [Link](../Solution.lean#L520) · [Axioms](../Axioms.lean#L33) |
| 28 | [`hard_square_upper`](../Challenge.lean#L483) | Rational upper bound on $C_\square$ from the local integer price certificate | [Proof](../XXZ/Results.lean#L437) · [Link](../Solution.lean#L527) · [Axioms](../Axioms.lean#L34) |
| 29 | [`auxiliary_gap`](../Challenge.lean#L486) | Ground-state uniqueness and spectral gap under a positive transverse source on the closed easy plane | [Proof](../XXZ/Results.lean#L442) · [Link](../Solution.lean#L532) · [Axioms](../Axioms.lean#L35) |
| 30 | [`hard_square_stripes`](../Challenge.lean#L488) | Exclusion-stripe trial states and the lower bound $4/\pi \le C_\square$ | [Proof](../XXZ/Results.lean#L446) · [Link](../Solution.lean#L536) · [Axioms](../Axioms.lean#L36) |

## Neutral observables, transverse source, and repulsive center

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 31 | [`neutral_sign`](../Challenge.lean#L492) | Nonnegativity of neutral word expectations and strict positivity in the band interior | [Proof](../XXZ/Results.lean#L455) · [Link](../Solution.lean#L542) · [Axioms](../Axioms.lean#L37) |
| 32 | [`occupation_determines`](../Challenge.lean#L497) | Determination of neutral expectations by finite-support occupation distributions | [Proof](../XXZ/Results.lean#L464) · [Link](../Solution.lean#L549) · [Axioms](../Axioms.lean#L38) |
| 33 | [`field_kernel`](../Challenge.lean#L501) | Positivity and integral sum rule of the imaginary-time kernel under a positive transverse field | [Proof](../XXZ/Results.lean#L470) · [Link](../Solution.lean#L555) · [Axioms](../Axioms.lean#L39) |
| 34 | [`polarized`](../Challenge.lean#L505) | Uniqueness of the maximally $x$-polarized minimizer on the closed easy plane | [Proof](../XXZ/Results.lean#L476) · [Link](../Solution.lean#L561) · [Axioms](../Axioms.lean#L40) |
| 35 | [`disordered`](../Challenge.lean#L508) | Ground-state uniqueness, cooling, and optical response when $M = 0$ | [Proof](../XXZ/Results.lean#L483) · [Link](../Solution.lean#L566) · [Axioms](../Axioms.lean#L41) |
| 36 | [`gaussian_domination`](../Challenge.lean#L513) | Transverse and longitudinal Gaussian domination on even tori | [Proof](../XXZ/Results.lean#L493) · [Link](../Solution.lean#L573) · [Axioms](../Axioms.lean#L42) |
| 37 | [`quadratic_charge`](../Challenge.lean#L521) | Quadratic charge cost and inverse-volume lower bound on even tori | [Proof](../XXZ/Results.lean#L503) · [Link](../Solution.lean#L583) · [Axioms](../Axioms.lean#L43) |
| 38 | [`repulsive_center`](../Challenge.lean#L525) | Common half filling and quadratic pressure upper bound at the repulsive center | [Proof](../XXZ/Results.lean#L510) · [Link](../Solution.lean#L588) · [Axioms](../Axioms.lean#L44) |
| 39 | [`center_condensation`](../Challenge.lean#L530) | Pointwise one-body correlation limit and window-average error at the repulsive center | [Proof](../XXZ/Results.lean#L519) · [Link](../Solution.lean#L595) · [Axioms](../Axioms.lean#L45) |
| 40 | [`center_stagger`](../Challenge.lean#L534) | Pointwise staggered correlation limit and window-average error at positive repulsion | [Proof](../XXZ/Results.lean#L524) · [Link](../Solution.lean#L600) · [Axioms](../Axioms.lean#L46) |
| 41 | [`center_continuity`](../Challenge.lean#L538) | Continuity of long-range order along the graph of minimizing states | [Proof](../XXZ/Results.lean#L529) · [Link](../Solution.lean#L605) · [Axioms](../Axioms.lean#L47) |
| 42 | [`strong_stagger`](../Challenge.lean#L544) | Explicit checkerboard order lower bound in the strong-repulsion regime | [Proof](../XXZ/Results.lean#L539) · [Link](../Solution.lean#L613) · [Axioms](../Axioms.lean#L48) |
| 43 | [`center_optical_profile`](../Challenge.lean#L548) | Lower bound on bulk optical Drude weight in terms of condensate density at repulsive half filling | [Proof](../XXZ/Results.lean#L546) · [Link](../Solution.lean#L618) · [Axioms](../Axioms.lean#L49) |
| 44 | [`center_strip`](../Challenge.lean#L556) | Joint lower bound on condensation and positive-frequency response at weak repulsion | [Proof](../XXZ/Results.lean#L555) · [Link](../Solution.lean#L627) · [Axioms](../Axioms.lean#L50) |

## Transverse-field pressure and repulsive easy-plane center

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 45 | [`transverse_pressure`](../Challenge.lean#L560) | Real analyticity of pressure at positive transverse field and one-sided derivative at zero | [Proof](../XXZ/Results.lean#L561) · [Link](../Solution.lean#L633) · [Axioms](../Axioms.lean#L51) |
| 46 | [`tangential_pressure`](../Challenge.lean#L568) | Real analyticity of directional coupling derivatives at positive transverse field | [Proof](../XXZ/Results.lean#L575) · [Link](../Solution.lean#L643) · [Axioms](../Axioms.lean#L52) |
| 47 | [`center_neutral`](../Challenge.lean#L577) | Neutral agreement and uniform finite-box convergence at the repulsive easy-plane center | [Proof](../XXZ/Results.lean#L589) · [Link](../Solution.lean#L654) · [Axioms](../Axioms.lean#L53) |
| 48 | [`center_cooling`](../Challenge.lean#L581) | Grand-canonical Gibbs cooling at the repulsive easy-plane center | [Proof](../XXZ/Results.lean#L598) · [Link](../Solution.lean#L660) · [Axioms](../Axioms.lean#L54) |
| 49 | [`center_circle`](../Challenge.lean#L585) | Extreme-state classification and condensate density at the repulsive easy-plane center | [Proof](../XXZ/Results.lean#L607) · [Link](../Solution.lean#L666) · [Axioms](../Axioms.lean#L55) |
| 50 | [`center_optical`](../Challenge.lean#L591) | Optical limit and lower bound at the repulsive easy-plane center | [Proof](../XXZ/Results.lean#L623) · [Link](../Solution.lean#L674) · [Axioms](../Axioms.lean#L56) |
| 51 | [`center_strip_optical`](../Challenge.lean#L596) | Strictly positive optical Drude weight in the weak-repulsion center interval | [Proof](../XXZ/Results.lean#L634) · [Link](../Solution.lean#L680) · [Axioms](../Axioms.lean#L57) |
| 52 | [`field_support`](../Challenge.lean#L599) | Volume-independent quadratic bound for zero-mean modulations of a uniform transverse field | [Proof](../XXZ/Results.lean#L648) · [Link](../Solution.lean#L685) · [Axioms](../Axioms.lean#L58) |

## Full easy plane and nonzero-field isotropic boundary

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 53 | [`plane_neutral`](../Challenge.lean#L604) | Charge-neutral agreement and uniform ground-state convergence across the open easy plane | [Proof](../XXZ/Results.lean#L656) · [Link](../Solution.lean#L692) · [Axioms](../Axioms.lean#L59) |
| 54 | [`plane_cooling`](../Challenge.lean#L608) | Unique symmetric minimizer and simultaneous/box-first cooling across the open easy plane | [Proof](../XXZ/Results.lean#L665) · [Link](../Solution.lean#L698) · [Axioms](../Axioms.lean#L60) |
| 55 | [`plane_circle`](../Challenge.lean#L612) | Extreme-state uniqueness or $U(1)$ circle classification and condensate identity on the easy plane | [Proof](../XXZ/Results.lean#L674) · [Link](../Solution.lean#L704) · [Axioms](../Axioms.lean#L61) |
| 56 | [`plane_optical`](../Challenge.lean#L616) | Existence, uniqueness, isotropy, and upper bound for the optical Drude weight on the easy plane | [Proof](../XXZ/Results.lean#L684) · [Link](../Solution.lean#L710) · [Axioms](../Axioms.lean#L62) |
| 57 | [`plane_coherence`](../Challenge.lean#L620) | Pointwise one-body correlation limit for every easy-plane minimizer | [Proof](../XXZ/Results.lean#L692) · [Link](../Solution.lean#L715) · [Axioms](../Axioms.lean#L63) |
| 58 | [`plane_local`](../Challenge.lean#L623) | Continuity of neutral expectations over arbitrary easy-plane minimizer selections | [Proof](../XXZ/Results.lean#L696) · [Link](../Solution.lean#L719) · [Axioms](../Axioms.lean#L64) |
| 59 | [`plane_equation`](../Challenge.lean#L626) | Easy-plane equation of state, density continuity, and full open-band density coverage | [Proof](../XXZ/Results.lean#L701) · [Link](../Solution.lean#L724) · [Axioms](../Axioms.lean#L65) |
| 60 | [`boundary_equation`](../Challenge.lean#L631) | Continuous differentiability of pressure in $\mu$ up to the antiferromagnetic isotropic boundary | [Proof](../XXZ/Results.lean#L708) · [Link](../Solution.lean#L730) · [Axioms](../Axioms.lean#L66) |
| 61 | [`boundary_filling`](../Challenge.lean#L634) | Continuity of density across the isotropic boundary including approach from the easy axis | [Proof](../XXZ/Results.lean#L713) · [Link](../Solution.lean#L735) · [Axioms](../Axioms.lean#L67) |
| 62 | [`isotropic_neutral`](../Challenge.lean#L637) | Charge-neutral agreement and uniform convergence on the nonzero-field isotropic face | [Proof](../XXZ/Results.lean#L718) · [Link](../Solution.lean#L740) · [Axioms](../Axioms.lean#L68) |
| 63 | [`isotropic_cooling`](../Challenge.lean#L641) | Simultaneous and box-first Gibbs cooling on the nonzero-field isotropic face | [Proof](../XXZ/Results.lean#L727) · [Link](../Solution.lean#L746) · [Axioms](../Axioms.lean#L69) |
| 64 | [`isotropic_circle`](../Challenge.lean#L645) | Extreme-state classification and condensate density on the nonzero-field isotropic face | [Proof](../XXZ/Results.lean#L736) · [Link](../Solution.lean#L752) · [Axioms](../Axioms.lean#L70) |
| 65 | [`isotropic_optical`](../Challenge.lean#L649) | Existence, uniqueness, isotropy, and upper bound for optical weight on the nonzero-field isotropic face | [Proof](../XXZ/Results.lean#L746) · [Link](../Solution.lean#L758) · [Axioms](../Axioms.lean#L71) |
| 66 | [`isotropic_coherence`](../Challenge.lean#L653) | Pointwise one-body correlation limit on the nonzero-field isotropic face | [Proof](../XXZ/Results.lean#L754) · [Link](../Solution.lean#L763) · [Axioms](../Axioms.lean#L72) |

## Orbital mixtures, periodic states, and the Néel sphere

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 67 | [`phase_law`](../Challenge.lean#L656) | Single $U(1)$ orbit Borel mixture law for all minimizers, with unique law when $M > 0$ | [Proof](../XXZ/Results.lean#L758) · [Link](../Solution.lean#L767) · [Axioms](../Axioms.lean#L73) |
| 68 | [`maximal_clustering`](../Challenge.lean#L661) | Spatial clustering of the maximally $x$-polarized minimizer on the closed easy plane | [Proof](../XXZ/Results.lean#L765) · [Link](../Solution.lean#L774) · [Axioms](../Axioms.lean#L74) |
| 69 | [`periodic_rigidity`](../Challenge.lean#L664) | One-cell translation invariance of every periodic minimizer on the easy plane and nonzero-field isotropic face | [Proof](../XXZ/Results.lean#L769) · [Link](../Solution.lean#L778) · [Axioms](../Axioms.lean#L75) |
| 70 | [`neel_sphere`](../Challenge.lean#L667) | Continuous $\mathbb S^2$ Néel orbit, spatial clustering, and Borel mixture law for all periodic minimizers | [Proof](../XXZ/Results.lean#L773) · [Link](../Solution.lean#L782) · [Axioms](../Axioms.lean#L76) |
| 71 | [`euclidean_unique`](../Challenge.lean#L675) | Uniqueness of bounded imaginary-time correlation tables for a fixed initial state | [Proof](../XXZ/Results.lean#L783) · [Link](../Solution.lean#L792) · [Axioms](../Axioms.lean#L77) |
| 72 | [`maximal_time_cluster`](../Challenge.lean#L678) | Imaginary-time clustering of the maximally $x$-polarized minimizer on the closed easy plane | [Proof](../XXZ/Results.lean#L787) · [Link](../Solution.lean#L796) · [Axioms](../Axioms.lean#L78) |
| 73 | [`neel_time_cluster`](../Challenge.lean#L681) | Imaginary-time clustering for every direction on the $\mathbb S^2$ Néel sphere | [Proof](../XXZ/Results.lean#L791) · [Link](../Solution.lean#L800) · [Axioms](../Axioms.lean#L79) |

## Thermal pressure and half-filled order parameters

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 74 | [`thermal_pressure`](../Challenge.lean#L684) | All-integer-side thermal pressure limit, temperature-uniform surface error, and cooling limit | [Proof](../XXZ/Results.lean#L796) · [Link](../Solution.lean#L805) · [Axioms](../Axioms.lean#L80) |
| 75 | [`thermal_slopes`](../Challenge.lean#L689) | Supporting slopes of thermal pressure, Gibbs realization, and repulsive-center bounds | [Proof](../XXZ/Results.lean#L804) · [Link](../Solution.lean#L812) · [Axioms](../Axioms.lean#L81) |
| 76 | [`axis_magnitude`](../Challenge.lean#L694) | Attainment of maximal staggered magnetization and common $b_z$ across one-cell easy-axis minimizers | [Proof](../XXZ/Results.lean#L812) · [Link](../Solution.lean#L819) · [Axioms](../Axioms.lean#L82) |
| 77 | [`axis_continuity`](../Challenge.lean#L697) | Continuity of checkerboard order $b_z$ along the easy-axis zero-field line | [Proof](../XXZ/Results.lean#L817) · [Link](../Solution.lean#L824) · [Axioms](../Axioms.lean#L83) |
| 78 | [`tilt_bound`](../Challenge.lean#L700) | Tilted trial-state pressure lower bound and order-dependent upper bound on plateau half-width | [Proof](../XXZ/Results.lean#L821) · [Link](../Solution.lean#L828) · [Axioms](../Axioms.lean#L84) |
| 79 | [`explicit_center`](../Challenge.lean#L705) | Two-moment condensation and optical lower bounds for $0 \le \Delta \le 1/9$ | [Proof](../XXZ/Results.lean#L828) · [Link](../Solution.lean#L835) · [Axioms](../Axioms.lean#L85) |
| 80 | [`explicit_axis`](../Challenge.lean#L709) | Explicit uniform checkerboard lower bound for $\Delta \ge 9/5$ | [Proof](../XXZ/Results.lean#L834) · [Link](../Solution.lean#L841) · [Axioms](../Axioms.lean#L86) |
| 81 | [`center_power`](../Challenge.lean#L711) | Spatial and imaginary-time power bounds for orthogonal correlations on $0 \le \Delta \le 1$ | [Proof](../XXZ/Results.lean#L838) · [Link](../Solution.lean#L845) · [Axioms](../Axioms.lean#L87) |
| 82 | [`center_decay`](../Challenge.lean#L716) | Orthogonal correlation decay in the $x$-polarized state along the repulsive zero-field line | [Proof](../XXZ/Results.lean#L849) · [Link](../Solution.lean#L851) · [Axioms](../Axioms.lean#L88) |
| 83 | [`neel_sum_rule`](../Challenge.lean#L721) | Sum rule $\rho_0 + b_z = r_N^2$ at the isotropic Heisenberg point | [Proof](../XXZ/Results.lean#L855) · [Link](../Solution.lean#L857) · [Axioms](../Axioms.lean#L89) |
| 84 | [`center_endpoint`](../Challenge.lean#L724) | Continuity of $M$ up to isotropy and vanishing checkerboard order inside the repulsive easy plane | [Proof](../XXZ/Results.lean#L862) · [Link](../Solution.lean#L861) · [Axioms](../Axioms.lean#L90) |
| 85 | [`axis_disjoint`](../Challenge.lean#L727) | Vanishing transverse order and zero one-body limit at the easy-axis center | [Proof](../XXZ/Results.lean#L867) · [Link](../Solution.lean#L866) · [Axioms](../Axioms.lean#L91) |
| 86 | [`checker_absence`](../Challenge.lean#L730) | Vanishing checkerboard Bragg weight across the easy plane and nonzero-field isotropic boundary | [Proof](../XXZ/Results.lean#L872) · [Link](../Solution.lean#L871) · [Axioms](../Axioms.lean#L92) |
| 87 | [`repulsive_intensity`](../Challenge.lean#L733) | State independence and continuity of $\rho_0 + b_z$ across the isotropic point at zero field | [Proof](../XXZ/Results.lean#L876) · [Link](../Solution.lean#L875) · [Axioms](../Axioms.lean#L93) |

## Strong-repulsion plateau and lower edge

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 88 | [`strong_plateau`](../Challenge.lean#L737) | Plateau half-width lower bound and every-even-torus charge gap for $K \ge 128t$ | [Proof](../XXZ/Results.lean#L882) · [Link](../Solution.lean#L881) · [Axioms](../Axioms.lean#L94) |
| 89 | [`strong_thermal`](../Challenge.lean#L740) | Exponential convergence of center thermal pressure to zero temperature at strong repulsion | [Proof](../XXZ/Results.lean#L888) · [Link](../Solution.lean#L886) · [Axioms](../Axioms.lean#L95) |
| 90 | [`strong_tangent`](../Challenge.lean#L743) | Exponential low-temperature density concentration across the maximal plateau interior for $K \ge 128t$ | [Proof](../XXZ/Results.lean#L893) · [Link](../Solution.lean#L891) · [Axioms](../Axioms.lean#L96) |
| 91 | [`edge_charge`](../Challenge.lean#L747) | Eventual every-even-torus charge gap governed by $C_\square$ at strong repulsion | [Proof](../XXZ/Results.lean#L899) · [Link](../Solution.lean#L897) · [Axioms](../Axioms.lean#L97) |
| 92 | [`edge_limit`](../Challenge.lean#L750) | Uniform convergence $\mu_c / t \to C_\square$ as $K/t \to \infty$ | [Proof](../XXZ/Results.lean#L904) · [Link](../Solution.lean#L902) · [Axioms](../Axioms.lean#L98) |

## Quantitative pressure and correlation bounds

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 93 | [`rotated_trial`](../Challenge.lean#L753) | Pressure lower bounds from two finite-step rotated trial states | [Proof](../XXZ/Results.lean#L909) · [Link](../Solution.lean#L907) · [Axioms](../Axioms.lean#L99) |
| 94 | [`cluster_pressure`](../Challenge.lean#L757) | Isotropic pressure upper bound from the 12-site local certificate | [Proof](../XXZ/Results.lean#L915) · [Link](../Solution.lean#L913) · [Axioms](../Axioms.lean#L100) |
| 95 | [`cluster_center`](../Challenge.lean#L759) | Condensation and optical lower bounds for $0 \le \Delta \le 89/200$ at half filling | [Proof](../XXZ/Results.lean#L923) · [Link](../Solution.lean#L917) · [Axioms](../Axioms.lean#L101) |
| 96 | [`cluster_axis`](../Challenge.lean#L763) | Uniform checkerboard order lower bound for $\Delta \ge 6/5$ | [Proof](../XXZ/Results.lean#L929) · [Link](../Solution.lean#L923) · [Axioms](../Axioms.lean#L102) |
| 97 | [`time_distance`](../Challenge.lean#L765) | Bound on equal-time spatial correlations from same-site imaginary-time correlations | [Proof](../XXZ/Results.lean#L933) · [Link](../Solution.lean#L927) · [Axioms](../Axioms.lean#L103) |
| 98 | [`xy_power`](../Challenge.lean#L769) | Spatial and imaginary-time power bounds across the nonsaturated XY band | [Proof](../XXZ/Results.lean#L939) · [Link](../Solution.lean#L933) · [Axioms](../Axioms.lean#L104) |
| 99 | [`xy_decay`](../Challenge.lean#L774) | Stretched-logarithmic orthogonal correlation decay across the XY band | [Proof](../XXZ/Results.lean#L945) · [Link](../Solution.lean#L939) · [Axioms](../Axioms.lean#L105) |

## Insertion, exchange, and low-energy phase rigidity

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 100 | [`insertion_moment`](../Challenge.lean#L778) | Laplace-transform bound for particle-insertion amplitude ratios on arbitrary site sets | [Proof](../XXZ/Results.lean#L954) · [Link](../Solution.lean#L944) · [Axioms](../Axioms.lean#L106) |
| 101 | [`exchange_tail`](../Challenge.lean#L783) | Tail probability bound for nearest-neighbor exchange amplitude ratios at any coupling $K$ | [Proof](../XXZ/Results.lean#L960) · [Link](../Solution.lean#L950) · [Axioms](../Axioms.lean#L107) |
| 102 | [`sparse_rate`](../Challenge.lean#L788) | Upper bound on events where particle or hole insertions are simultaneously suppressed | [Proof](../XXZ/Results.lean#L967) · [Link](../Solution.lean#L957) · [Axioms](../Axioms.lean#L108) |
| 103 | [`transfer_test`](../Challenge.lean#L794) | Finite-distance current bound against arbitrary trial vectors | [Proof](../XXZ/Results.lean#L974) · [Link](../Solution.lean#L964) · [Axioms](../Axioms.lean#L109) |
| 104 | [`order_neighborhood`](../Challenge.lean#L802) | Order, super-logarithmic decay, and positive optical weight in open neighborhoods of the XY band and weak repulsion | [Proof](../XXZ/Results.lean#L990) · [Link](../Solution.lean#L973) · [Axioms](../Axioms.lean#L110) |
| 105 | [`local_magnetization_bound`](../Challenge.lean#L810) | Single-site magnetization ceiling controlled by total energy excess | [Proof](../XXZ/Results.lean#L1002) · [Link](../Solution.lean#L983) · [Axioms](../Axioms.lean#L111) |
| 106 | [`local_magnetization_attainment`](../Challenge.lean#L815) | Simultaneous polarization on finitely many shifted sites at arbitrarily small energy excess | [Proof](../XXZ/Results.lean#L1009) · [Link](../Solution.lean#L990) · [Axioms](../Axioms.lean#L112) |
| 107 | [`local_window_bound`](../Challenge.lean#L822) | Condensation upper bound on large square windows for low-energy trial states | [Proof](../XXZ/Results.lean#L1017) · [Link](../Solution.lean#L998) · [Axioms](../Axioms.lean#L113) |
| 108 | [`local_phase_equal`](../Challenge.lean#L828) | Uniform vanishing of fixed-distance complex magnetization differences in low-energy states | [Proof](../XXZ/Results.lean#L1025) · [Link](../Solution.lean#L1006) · [Axioms](../Axioms.lean#L114) |
| 109 | [`polynomial_phase_rigidity`](../Challenge.lean#L834) | Phase-difference control out to arbitrary inverse powers of the total energy excess | [Proof](../XXZ/Results.lean#L1033) · [Link](../Solution.lean#L1014) · [Axioms](../Axioms.lean#L115) |
| 110 | [`polynomial_local_order`](../Challenge.lean#L842) | Recovery of local condensate density on large windows within polynomial excess range | [Proof](../XXZ/Results.lean#L1043) · [Link](../Solution.lean#L1024) · [Axioms](../Axioms.lean#L116) |
| 111 | [`robust_exchange`](../Challenge.lean#L850) | Directed-exchange probability bound resilient to configuration-dependent exclusions | [Proof](../XXZ/Results.lean#L1052) · [Link](../Solution.lean#L1033) · [Axioms](../Axioms.lean#L117) |
| 112 | [`ordered_current`](../Challenge.lean#L860) | Uniform low-energy current bound for all site pairs in a square of side $2^{n^{10}}$ | [Proof](../XXZ/Results.lean#L1063) · [Link](../Solution.lean#L1044) · [Axioms](../Axioms.lean#L118) |

## Ordered-phase response and continuity of $M$

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 113 | [`ordered_decay`](../Challenge.lean#L869) | Stretched-logarithmic spatial and imaginary-time orthogonal decay wherever $M > 0$ | [Proof](../XXZ/Results.lean#L1083) · [Link](../Solution.lean#L1054) · [Axioms](../Axioms.lean#L119) |
| 114 | [`ordered_optical`](../Challenge.lean#L874) | Strict positivity, uniqueness, and isotropy of the optical Drude weight wherever $M > 0$ | [Proof](../XXZ/Results.lean#L1090) · [Link](../Solution.lean#L1061) · [Axioms](../Axioms.lean#L120) |
| 115 | [`plane_continuity`](../Challenge.lean#L879) | Joint three-parameter continuity of $M$ on the easy plane and openness of the ordered phase | [Proof](../XXZ/Results.lean#L1097) · [Link](../Solution.lean#L1068) · [Axioms](../Axioms.lean#L121) |
| 116 | [`star_pressure`](../Challenge.lean#L882) | Center pressure lower bounds from qubit-star trial states with auxiliary spins eliminated | [Proof](../XXZ/Results.lean#L1101) · [Link](../Solution.lean#L1072) · [Axioms](../Axioms.lean#L122) |
| 117 | [`boundary_continuity`](../Challenge.lean#L886) | Joint three-parameter continuity of $M$ up to and including the antiferromagnetic isotropic face | [Proof](../XXZ/Results.lean#L1107) · [Link](../Solution.lean#L1078) · [Axioms](../Axioms.lean#L123) |

## Isotropic point and uniform neighborhood bounds

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 118 | [`spatial_upper`](../Challenge.lean#L889) | Isotropic pressure ceiling from the integer spatial Gram certificate | [Proof](../XXZ/Results.lean#L1111) · [Link](../Solution.lean#L1082) · [Axioms](../Axioms.lean#L124) |
| 119 | [`strip_pressure`](../Challenge.lean#L892) | Two affine center pressure lower bounds from width-1 and width-2 reflected strips | [Proof](../XXZ/Results.lean#L1119) · [Link](../Solution.lean#L1087) · [Axioms](../Axioms.lean#L125) |
| 120 | [`turned_pressure`](../Challenge.lean#L896) | Quarter-turn center pressure comparison and rotated variational lower bound | [Proof](../XXZ/Results.lean#L1125) · [Link](../Solution.lean#L1093) · [Axioms](../Axioms.lean#L126) |
| 121 | [`neel_lower`](../Challenge.lean#L901) | Uniform lower bound $r_N^2 \ge 81/10000$ on the squared Néel sphere radius | [Proof](../XXZ/Results.lean#L1131) · [Link](../Solution.lean#L1099) · [Axioms](../Axioms.lean#L127) |
| 122 | [`isotropic_neighborhood`](../Challenge.lean#L904) | Common neighborhood of isotropy with condensation and positive optical weight on $\Delta \le 1$ and checkerboard order on $\Delta > 1$ | [Proof](../XXZ/Results.lean#L1135) · [Link](../Solution.lean#L1103) · [Axioms](../Axioms.lean#L128) |
| 123 | [`width_sqrt`](../Challenge.lean#L913) | Square-root upper bound $h_c/J \le 39\sqrt{\Delta - 1}$ for $1 < \Delta \le 2$ | [Proof](../XXZ/Results.lean#L1145) · [Link](../Solution.lean#L1113) · [Axioms](../Axioms.lean#L129) |
| 124 | [`isotropic_band`](../Challenge.lean#L917) | Explicit two-sided zero-field order lower bounds within $|\Delta - 1| \le 1/4200$ | [Proof](../XXZ/Results.lean#L1150) · [Link](../Solution.lean#L1118) · [Axioms](../Axioms.lean#L130) |

## Global order bounds, plateau theorem, and sharp asymptotics

| # | Public theorem | Summary | Proof route |
| ---: | --- | --- | --- |
| 125 | [`checkerboard_order`](../Challenge.lean#L922) | Uniform zero-field checkerboard lower bound $b_z \ge 1/2000$ throughout $\Delta > 1$ | [Proof](../XXZ/Results.lean#L1156) · [Link](../Solution.lean#L1124) · [Axioms](../Axioms.lean#L131) |
| 126 | [`axis_endpoint`](../Challenge.lean#L925) | Convergence of easy-axis checkerboard order $b_z \to r_N^2$ as $\Delta \downarrow 1$ | [Proof](../XXZ/Results.lean#L1160) · [Link](../Solution.lean#L1128) · [Axioms](../Axioms.lean#L132) |
| 127 | [`neel_pair`](../Challenge.lean#L930) | Strict positivity of nearest-neighbor pair annihilation in the $x$-polarized isotropic state | [Proof](../XXZ/Results.lean#L1169) · [Link](../Solution.lean#L1134) · [Axioms](../Axioms.lean#L133) |
| 128 | [`repulsive_plane`](../Challenge.lean#L934) | Uniform $\rho_0 \ge 1/1000$ and $D_a \ge t/1000$ across the entire repulsive easy-plane zero-field line | [Proof](../XXZ/Results.lean#L1179) · [Link](../Solution.lean#L1139) · [Axioms](../Axioms.lean#L134) |
| 129 | [`ordered_region`](../Challenge.lean#L939) | Open two-dimensional ordered phase containing neighborhoods of the XY slice, repulsive center, and isotropy | [Proof](../XXZ/Results.lean#L1185) · [Link](../Solution.lean#L1145) · [Axioms](../Axioms.lean#L135) |
| 130 | [`axis_plateau`](../Challenge.lean#L946) | Full easy-axis plateau theorem: $h_c > 0$, even-periodicity charge gap, and exponential low-temperature tangent concentration | [Proof](../XXZ/Results.lean#L1193) · [Link](../Solution.lean#L1153) · [Axioms](../Axioms.lean#L136) |
| 131 | [`hard_square_strict`](../Challenge.lean#L953) | Height-nine strict lower bound $4/\pi < 1.273432 < C_\square < 1.4241659$ transferred to eventual $\mu_c/t$ | [Proof](../XXZ/Results.lean#L1209) · [Link](../Solution.lean#L1161) · [Axioms](../Axioms.lean#L137) |
| 132 | [`width_linear`](../Challenge.lean#L957) | Uniform two-sided plateau closing corridor $c d \le h_c/J \le 39\sqrt{d}$ as $d = \Delta - 1 \downarrow 0$ | [Proof](../XXZ/Results.lean#L1223) · [Link](../Solution.lean#L1166) · [Axioms](../Axioms.lean#L138) |
