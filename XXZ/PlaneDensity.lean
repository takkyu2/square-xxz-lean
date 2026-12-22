module

public import XXZ.Coherence
public import XXZ.Vacuum

/-!
# Continuity of all fixed neutral probes and the equation of state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t K μ : ℝ} {ω : State} {p : Parameters}

theorem neutral_continuous (v : Parameters → State)
    (hv : ∀ z, Minimizes z.1 z.2.1 z.2.2 (v z)) (w : Word Cell) (hw : charge w = 0)
    (hp : p ∈ easyPlane) : ContinuousAt (fun z => v z w) p := by
  apply tendsto_of_subseq_tendsto
  intro z hz
  obtain ⟨ω,u,_,hu,he⟩ := ti_subseq (m := v ∘ z) (fun i => (hv _).1)
  have h := min_limit (hz.comp hu.tendsto_atTop) he (fun n => hv _)
  have hh := Selection.plane_agreement hp.1 hp.2 p.2.2 ω (v p) h (hv _) w hw
  refine ⟨u,?_⟩
  dsimp only
  rw [← hh]
  exact tendsto_pi_nhds.mp he w

theorem plane_deriv (ht : 0 < t) (hk : |K| < 2*t) (h : Minimizes t K μ ω) :
    HasDerivAt (pressure t K) (rho ω) μ :=
  ((Selection.plane_agreement ht hk μ).fixed h).deriv

theorem plane_filling (hp : p ∈ easyPlane) :
    ContinuousAt (fun z : Parameters => filling z.1 z.2.1 z.2.2) p := by
  let v : Parameters → State := fun z => chosen z.1 z.2.1 z.2.2
  have hv (z : Parameters) : Minimizes z.1 z.2.1 z.2.2 (v z) := chosen_min ..
  have he : ContinuousAt (fun z => rho (v z)) p :=
    Complex.continuous_re.continuousAt.comp
      (neutral_continuous v hv [(0,true),(0,false)] (by decide) hp)
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [open_plane.mem_nhds hp] with z hz
  exact (plane_deriv hz.1 hz.2 (hv z)).deriv

theorem plane_cont (ht : 0 < t) (hk : |K| < 2*t) : Continuous (filling t K) := by
  refine continuous_iff_continuousAt.mpr fun μ => ?_
  have he : ContinuousAt (fun v : ℝ => (t,K,v)) μ := by fun_prop
  exact ContinuousAt.comp (f := fun v : ℝ => (t,K,v)) (plane_filling (p := (t,K,μ)) ⟨ht,hk⟩) he

theorem plane_smooth (ht : 0 < t) (hk : |K| < 2*t) : ContDiff ℝ 1 (pressure t K) :=
  contDiff_one_iff_deriv.mpr ⟨fun μ => (plane_deriv ht hk (chosen_min t K μ)).differentiableAt,
    plane_cont ht hk⟩

theorem plane_onto (ht : 0 < t) (hk : |K| < 2*t) :
    Set.SurjOn (filling t K) (band t K) (Set.Ioo 0 1) := by
  have hl : -2*t < K := by linarith [(abs_lt.mp hk).1]
  have ha : filling t K (-4*t) = 0 :=
    (plane_deriv ht hk (chosen_min t K _)).deriv.trans (empty_endpoint ht hl le_rfl (chosen_min ..))
  have hb : filling t K (4*K+4*t) = 1 :=
    (plane_deriv ht hk (chosen_min t K _)).deriv.trans (full_endpoint ht hl le_rfl (chosen_min ..))
  have he := intermediate_value_Icc (by linarith : -4*t ≤ 4*K+4*t) (plane_cont ht hk).continuousOn
  rw [ha,hb] at he
  intro r hr
  obtain ⟨μ,⟨hu,hv⟩,rfl⟩ := he ⟨hr.1.le,hr.2.le⟩
  exact ⟨μ,⟨hu.lt_of_ne (by rintro rfl; linarith [hr.1]),
      hv.lt_of_ne (by rintro rfl; linarith [hr.2])⟩,rfl⟩

end XY.Square
