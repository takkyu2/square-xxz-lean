module

public import XXZ.ReachOpen
public import XXZ.RebateOrder

/-!
# Continuity at every point of a propagated neighborhood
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

theorem common_limit {z : ℕ → Parameters} (hp : Side p) (hd : 0 < δ)
    (hz : Tendsto z atTop (𝓝 p)) (hs : ∀ i, Side (z i)) (hf : ∀ i, Starts D δ C (z i)) :
    Tendsto (fun i => magnetization (z i)) atTop (𝓝 (magnetization p)) := by
  choose v hv using fun i => maximal_exists (z i)
  have ht (i) := (hf i).limit (hs i) hd (hv i)
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨ω,r,_,hr,he⟩ := ti_subseq (m:=v ∘ u) (fun i => (hv _).1.1)
  have hm := min_limit (hz.comp (hu.comp hr.tendsto_atTop)) he (fun i => (hv _).1)
  have ha : Stable ω := stable_limit he (fun i => (ht _).1)
  have hb : Tail C ω := limit_cap he tendsto_id (fun i j hj x hx _ => (ht _).2.1 j hj x hx)
  have hc : 8*δ ≤ (amplitude ω).re := ge_of_tendsto' (amplitude_limit he) (fun i => (ht _).2.2)
  have hh := ha.top hp hm (by linarith) hb
  refine ⟨r,?_⟩
  rw [magnetization,← hh]
  exact (continuous_transverse.continuousAt.tendsto.comp he).congr (fun i => (hv _).2)

theorem continuous_area (hd : 0 < δ) (hf : ∀ z ∈ area p a, Starts D δ C z) :
    ContinuousOn magnetization (area p a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_seq_tendsto.mpr
  intro f he
  exact common_limit z.property.2 hd (continuous_subtype_val.continuousAt.tendsto.comp he)
    (fun i => (f i).property.2) (fun i => hf _ (f i).property)

theorem side_plane (hp : p ∈ easyPlane) : Side p :=
  ⟨⟨hp.1,hp.2.le⟩,(abs_lt.mp hp.2).1⟩

def regular := {p : Parameters | ∃ D δ C a : ℝ, 1 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ C ∧
  0 < a ∧ ∀ z ∈ area p a, Starts D δ C z}

def domain := easyPlane ∩ regular

theorem open_domain : IsOpen domain := by
  apply open_plane.inter
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨D,δ,C,a,hD,hd,hd',hc,ha,hf⟩
  filter_upwards [Metric.ball_mem_nhds p (half_pos ha)] with z hz
  refine ⟨D,δ,C,a/2,hD,hd,hd',hc,half_pos ha,fun w hw => hf _ ⟨?_,hw.2⟩⟩
  rw [Metric.mem_ball] at hz ⊢
  exact (dist_triangle w z p).trans_lt
    (by linarith only [hz,Metric.mem_ball.mp hw.1])

theorem domain_at (hp : p ∈ domain) :
    0 < magnetization p ∧ ContinuousAt magnetization p ∧
    ∃ D δ C : ℝ, 1 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ C ∧ Starts D δ C p := by
  obtain ⟨D,δ,C,a,hD,hd,hd',hc,ha,hf⟩ := hp.2
  have hs := side_plane hp.1
  have hm := in_area hs ha
  have hn : area p a ∈ 𝓝 p :=
    inter_mem (Metric.ball_mem_nhds p ha) (mem_of_superset (open_plane.mem_nhds hp.1)
      (fun _ h => side_plane h))
  exact ⟨lt_of_lt_of_le (by positivity) ((hf _ hm).pos hs hd),
    (continuous_area hd hf).continuousAt hn,D,δ,C,hD,hd,hd',hc,hf _ hm⟩

theorem xy (ht : 0 < t) (hm : μ ∈ Set.Ioo (-4*t) (4*t)) : (t,0,μ) ∈ domain := by
  have hk : |(0:ℝ)| < 2*t := by rw [abs_zero]; positivity
  exact ⟨⟨ht,hk⟩,neighborhood ⟨⟨ht,hk.le⟩,Or.inl rfl⟩ (zero_order ht hm)⟩

theorem strip (ht : 0 < t) (hk : 0 ≤ K) (hu : 100*K ≤ 89*t) : (t,K,2*K) ∈ domain := by
  have hv : |K| < 2*t := by rw [abs_of_nonneg hk]; linarith
  have hh := (Rebate.small ht hk hu).1
  have hm : 0 < M t K (2*K) := by
    rcases (M_nonneg t K (2*K)).eq_or_lt with he|he
    · rw [← he] at hh; norm_num at hh
    exact he
  exact ⟨⟨ht,hv⟩,neighborhood ⟨⟨ht,hv.le⟩,Or.inr ⟨hk,rfl⟩⟩ hm⟩

end XY.Square.Reach
