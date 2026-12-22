module

public import XXZ.ReachStable
public import XXZ.AxisAway
public import XXZ.CornerRule
public import XXZ.Coherence
public import XXZ.FieldCoherence

/-!
# Identification of clustered limits, including the isotropic antiferromagnet
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

def Side (p : Parameters) := Zone p.1 p.2.1 ∧ -(2*p.1) < p.2.1

theorem no_checker (h : TI ω) (hc : Clusters ω) : bz ω = 0 := by
  let w : Word Cell := [(0,true),(0,false)]
  have hh := Complex.continuous_re.continuousAt.tendsto.comp (hc w w)
  apply EasyAxis.no_checker h (r:=(ω w * ω w).re)
  apply hh.congr
  intro x
  simp only [w,Function.comp_apply,relabel_cons,relabel_nil,add_zero,List.cons_append,
    List.nil_append,joint]

theorem identifies (hp : Side (t,K,μ)) (hw : Minimizes t K μ ω) (hc : Clusters ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (((M t K μ)^2/4:ℝ):ℂ)) := by
  have hr : Zone t K := hp.1
  have ht := hr.pos
  rcases (abs_le.mp hr.bound).2.eq_or_lt with he|he
  · subst K
    by_cases hm : μ = 4*t
    · rw [show μ = 2*(2*t) by linarith] at hw ⊢
      have hv := Corner.law ht hw
      rw [no_checker hw.1 hc,add_zero] at hv
      rw [← hv]
      exact Instrument.pair_limit ht (by positivity) hw
    exact field_limit ht hm hw
  exact Pulse.coherence ht (abs_lt.mpr ⟨hp.2,he⟩) hw

theorem Stable.top (hs : Stable ω) (hp : Side (t,K,μ)) (hw : Minimizes t K μ ω)
    (ha : 0 ≤ (amplitude ω).re) (ht : Tail C ω) : transverse ω = M t K μ := by
  have hc := hs.clusters hw.1 ht
  have hh : Tendsto (corr ω 0) cofinite (𝓝 (conj (amplitude ω)*amplitude ω)) := by
    have he := hc [(0,true)] [(0,false)]
    rw [creation_amplitude hw.1.1] at he
    apply he.congr
    intro x
    simp [corr]
  have ha' := congrArg Complex.re (tendsto_nhds_unique hh (identifies hp hw hc))
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,hs.real,Complex.ofReal_re] at ha'
  rw [transverse_eq hw.1.1]
  exact (sq_eq_sq₀ (by positivity) (M_nonneg t K μ)).mp (by linarith only [ha'])

abbrev Family (p : Parameters) := Box p.1 p.2.1 p.2.2

theorem amplitude_limit {v : ℕ → State} (he : Tendsto v atTop (𝓝 ω)) :
    Tendsto (fun i => (amplitude (v i)).re) atTop (𝓝 (amplitude ω).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (continuous_amplitude.continuousAt.tendsto.comp he)

theorem box_limit {z : ℕ → Parameters} {q : ∀ i, Family (z i)}
    (hz : Tendsto z atTop (𝓝 p)) (hl : Tendsto (fun i => (q i).L) atTop atTop)
    (hs : Tendsto (fun i => (q i).h) atTop (𝓝 0)) (hq : ∀ i, PureField (q i))
    (he : Tendsto (fun i => (q i).state) atTop (𝓝 ω)) :
    Minimizes p.1 p.2.1 p.2.2 ω := by
  constructor
  · refine averaged_limit (ψ:=fun i => (q i).v) hl (fun i => (q i).unit) ?_
    simp only [fun i => average_eq_of_invariant _ _ (q i).uniform]
    exact he
  intro η hη
  have h₀ := hs.const_mul 2
  have h₁ := (energy_continuous.continuousAt.tendsto.comp (hz.prodMk_nhds he)).sub
    (h₀.mul (amplitude_limit he))
  have h₂ := (energy_continuous.continuousAt.tendsto.comp
    (hz.prodMk_nhds (tendsto_const_nhds (x:=η)))).sub (h₀.mul_const (amplitude η).re)
  have hc : Continuous (fun z : Parameters => 8*|z.1|+4*|z.2.1|) := by fun_prop
  have hh := ((hc.tendsto p).comp hz).div_atTop
    (tendsto_atTop_add_const_right _ 3 ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hl))
  have hv := le_of_tendsto_of_tendsto h₁ (h₂.add hh) (Eventually.of_forall fun i => by
    obtain ⟨E,_,hg⟩ := hq i
    exact hg.compare (q i).uniform hη)
  simpa only [mul_zero,zero_mul,sub_zero,add_zero] using hv

end XY.Square.Reach
