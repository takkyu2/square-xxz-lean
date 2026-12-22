module

public import XXZ.BeaconDelay
public import XXZ.BeaconPuncture
public import XXZ.ReachPowers

/-!
# The delayed current test implies stretched logarithmic decay of the one-site probe
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

theorem probe (g : Box t K μ) (u : ℝ) (x : Cell) :
    |(br (Bootstrap.probe g u) (wave g x)).re| ≤ len (delayed g x u) := by
  apply (Complex.abs_re_le_norm _).trans
  rw [Bootstrap.probe,smul_br,norm_mul,Complex.norm_conj,norm_neg,Complex.norm_I,
    one_mul,Decay.hot,br_adj,(Upper.kernel_symm (show g.H.IsHermitian from g.pos.isHermitian) u).eq]
  exact (Time.bound ..).trans_eq (by rw [Decay.source_unit,Real.sqrt_one,one_mul]; rfl)

theorem point (hd : Big k) (hg : PureField g) (hz : Zone t K) (hl : Azimuth.size k ≤ g.L)
    (hu : 0 ≤ u) (hs : skewWidth g k ≤ 12*rate k)
    (he : ∀ j : Site (Azimuth.size k), len (delayed g (liftSite (Azimuth.size k) j) u) ≤ rate k) :
    (amplitude g.state).re * Bootstrap.value g u ≤ 53*rate k := by
  obtain ⟨hS,hS'⟩ := puncture hd hl hs
  have hh : ∀ j ∈ (cells hl).erase 0,
      |(br (Bootstrap.probe g u) (Three.flow 0 j *ᵥ g.v)).re| ≤ rate k := by
    intro j hj
    obtain ⟨i,-,rfl⟩ := mem_map.mp (mem_erase.mp hj).2
    exact (probe g u _).trans (he i)
  have ht := Three.one_point (hg.law hz) g.real (Bootstrap.align g) hS
    (notMem_erase _ _) hh
  rw [Bootstrap.move] at ht
  have hp := Real.sqrt_le_one.mpr
    ((Bootstrap.probe_bound hg hz hu).trans (Bootstrap.value_bounds hg hz hu).2)
  apply ht.trans
  have hW := mul_le_of_le_one_left (len_nn (Three.mode ((cells hl).erase 0) *ᵥ g.v)) hp
  unfold len at hS' hW
  linarith only [hW,hS']

theorem lag (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ) :
    ∀ᶠ k in atTop, ∀ F, Euclidean t K μ ω F → ∀ u, span k ≤ u →
      ‖temporalW F u‖ ≤ (106/M t K μ)*rate k := by
  have hz : Zone t K := Drive.zone_of hp.1
  obtain ⟨a,ha⟩ := source_series hz.pos hz.bound hw hm
  filter_upwards [big,width hp hw hm a,at_window hp hw ha] with k hd h₁ h₂ F hF u hu
  have he := (span_pos k).le.trans hu
  have hh := (Reach.amplitude_limit a.tends).mul (Reach.value_limit ha hz hF he)
  have ht : (amplitude ω).re * ‖temporalW F u‖ ≤ 53*rate k := by
    apply le_of_tendsto hh
    filter_upwards [h₁,h₂ u hu,a.grows.eventually (eventually_ge_atTop (Azimuth.size k))] with i hi hj hl
    exact point hd (ha i) hz hl he hi hj
  rw [transverse_eq hw.1.1] at hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < M t K μ from hp.2),← hm]
  linarith only [ht]

end XY.Square.Beacon
