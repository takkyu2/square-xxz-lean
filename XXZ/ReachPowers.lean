module

public import XXZ.ReachContinuous
public import XXZ.BootPowers

/-!
# The dyadic estimates pass to space and imaginary time on the same infinite-volume state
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

variable {d : ℕ}

def Moment (d : ℕ) (C s a : ℝ) : Prop :=
  a ≤ 1 ∧ ∀ j : ℕ, 0 < j → 2^j ≤ s → a*(j:ℝ)^d ≤ C

theorem span_norm (x : Cell) : ‖x‖ = (span x : ℝ) := by
  rw [Prod.norm_def,span,Nat.cast_max,Int.norm_eq_abs,Int.norm_eq_abs]
  congr 1 <;> rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem Shape.at_span (h : Shape q.v A d (pad N)) (hx : 2^j ≤ span x)
    (hj : 0 < j) (hw : span x < pad N) :
    (spatialW q.state x).re * (j:ℝ)^d ≤ A := by
  have ha : Tile.Grid (pad N) (first x) := by unfold Tile.Grid first; unfold span at hw; dsimp; omega
  have hb : Tile.Grid (pad N) (last x) := by unfold Tile.Grid last; unfold span at hw; dsimp; omega
  have hi := h j hj _ _ ha hb ((far_iff ..).mp (by rwa [represent]))
  rw [Tile.cross,Tile.atSite,Tile.atSite,Decay.uniform_eval q.uniform,represent,
    le_div_iff₀ (by positivity)] at hi
  exact hi

theorem value_limit {F : Time.TableFlow} {u : Series t K μ ω}
    (hf : ∀ i, PureField (u.p i)) (hr : Zone t K) (hp : Euclidean t K μ ω F) (hs : 0 ≤ s) :
    Tendsto (fun i => value (u.p i) s) atTop (𝓝 ‖temporalW F s‖) := by
  refine (Decay.time_tend hf hr hp hs).congr fun i => ?_
  rw [Decay.field,project_zero,Decay.hot_value]
  rfl

theorem Starts.moments (hf : Starts D δ C p) (hp : Side p) (hD : 1 ≤ D)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 1 ≤ C) (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ω, Maximal p ω →
      (∀ x, Moment d B ‖x‖ ‖spatialW ω x‖) ∧
      ∀ F, Euclidean p.1 p.2.1 p.2.2 ω F → ∀ s, 0 ≤ s → Moment d B s ‖temporalW F s‖ := by
  obtain ⟨A,ha,hb⟩ := Bootstrap.powers hD hd hd' hc d
  obtain ⟨B,hB,hb'⟩ := shape_bridge d D A hD (by linarith)
  refine ⟨max A B,ha.trans (le_max_left ..),?_⟩
  intro ω hω
  obtain ⟨u,w,hw,hu⟩ := hf.series hp hd hω
  have hd₁ (i) := (hu i).1.data (patch_iff.mp (hu i).2)
  have hq (i) := (hu i).1.pure
  have heat (i) := hb (hd₁ i) (hu i).2
  have he (i) : Shape (u.p i).v B d (pad (w i)) := by
    apply hb' (hu i).1.pars (hq i) (hu i).1.bound _ (hu i).1.room
    intro j hj
    rw [le_div_iff₀ (by positivity)]
    exact heat i j hj _ le_rfl
  constructor
  · intro x
    rw [Decay.k_norm hq hp.1,Decay.k,show 4*((spatialW ω x).re/4) = (spatialW ω x).re by ring]
    have hlim := (continuous_W x).continuousAt.tendsto.comp u.tends
    constructor
    · apply le_of_tendsto hlim
      filter_upwards with i
      have hi := link_le (u.p i).real (u.p i).unit (project _ 0) (project _ x)
      rw [transverse_id (u.p i).real,Tile.cross,Decay.uniform_eval (u.p i).uniform,sub_zero] at hi
      exact hi
    intro j hj hx
    rw [span_norm] at hx
    apply le_trans _ (le_max_right ..)
    apply le_of_tendsto (hlim.mul_const _)
    filter_upwards [(pad_large.comp hw).eventually (eventually_gt_atTop (span x))] with i hi
    exact Shape.at_span (he i) (by exact_mod_cast hx) hj hi
  intro F hF s hs
  have hl := value_limit hq hp.1 hF hs
  refine ⟨le_of_tendsto hl (Eventually.of_forall fun i => (value_bounds (hq i) hp.1 hs).2),?_⟩
  intro j hj hj'
  exact (le_of_tendsto (hl.mul_const _) (Eventually.of_forall fun i =>
    heat i j hj s hj')).trans (le_max_left ..)

end XY.Square.Reach
