module

public import XXZ.ReachSpan
public import XXZ.FarWords

/-!
# Clustering for limits of boxes whose parameters vary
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

open Upper.Generating

structure Stable (ω : State) : Prop where
  real : (amplitude ω).im = 0
  words : ∀ x, StableTable (twin ω x)
  pairs : ∀ a b : Cell × Bool, ‖ω [a,b] - ω [a]*ω [b]‖ ≤ (spatialW ω (b.1-a.1)).re

theorem stable_box (hq : PureField q) (hr : Zone t K) : Stable q.state := by
  refine ⟨?_,fun x => hq.table hr.pos hr.bound (position x),?_⟩
  · have he := (Upper.fixed_ladder (0 : Site q.L) false).real q.real
    rw [q.uniform.destroy] at he
    exact he
  intro a b
  apply (hq.cross hr.pos hr.bound a b).trans
  change _ ≤ (spatialW (inBox q.L q.v) _).re
  rw [← Decay.uniform_eval q.uniform,← Tile.cross,← transverse_id q.real,
    Three.link,Upper.skew_corr q.real,one_mulVec]
  simp [Selection.act,Pulse.exciter,Pulse.letter,shiftMap,Upper.skew_eq]

theorem stable_limit {v : ℕ → State} (hl : Tendsto v atTop (𝓝 ω))
    (hs : ∀ i, Stable (v i)) : Stable ω := by
  refine ⟨?_,?_,?_⟩
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      (continuous_amplitude.continuousAt.tendsto.comp hl))
      (tendsto_const_nhds.congr fun i => (hs i).real.symm)
  · intro x
    have he : Continuous (fun v : State => twin v x) := by unfold twin; fun_prop
    exact Upper.Generating.closed.mem_of_tendsto ((he.tendsto _).comp hl)
      (Eventually.of_forall fun n => (hs n).words x)
  intro a b
  have hh := tendsto_pi_nhds.mp hl
  exact le_of_tendsto_of_tendsto (((hh [a,b]).sub ((hh [a]).mul (hh [b]))).norm)
    (((continuous_W _).tendsto _).comp hl)
    (Eventually.of_forall fun i => (hs i).pairs a b)

theorem Stable.pair_far (hs : Stable ω) (h : TI ω) (ht : Tail C ω) (a b : Cell × Bool) :
    Tendsto (fun x => ‖ω ([a] ++ plane.word x [b]) - ω [a]*ω [b]‖) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop 0).and
    ((width_limit C).eventually (gt_mem_nhds he))).exists
  have hv : Tendsto (fun x : Cell => x+b.1-a.1) cofinite cofinite :=
    (show Function.Injective (fun x : Cell => x+b.1-a.1) from
      fun _ _ h => add_right_cancel (sub_left_inj.mp h)).tendsto_cofinite
  have hw : ∀ᶠ z in cofinite, 2^j ≤ span z := by
    rw [eventually_cofinite]
    simpa only [not_le] using finite_span (2^j)
  filter_upwards [hv.eventually hw] with x hx
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _),
    ← show ω (plane.word x [b]) = ω [b] from h.2 x [b]]
  exact (hs.pairs a (x+b.1,b.2)).trans_lt ((ht _ hj _ hx).trans_lt hj')

theorem Stable.clusters (hs : Stable ω) (h : TI ω) (ht : Tail C ω) : Clusters ω := by
  have hp := hs.pair_far h ht
  intro w v
  let f := fun x => ‖ω (w ++ plane.word x v) - ω w * ω v‖
  let g := fun x => links (doubled false w) (doubled true v) (twin ω x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hc⟩ := comparison (doubled false w) (doubled true v) (half_pos hε)
  have hu (x) : f x ≤ ε/2 + C*g x := by
    rw [show f x = _ from (split_distance h w v x).symm]
    exact hc _ (hs.words x) (fun _ => h.1.bound _)
  have hh := ((links_far h hp w v).const_mul C).const_add (ε/2)
  rw [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_lt_self hε))] with x hx
  rw [dist_eq_norm]
  exact (hu x).trans_lt hx

end XY.Square.Reach
