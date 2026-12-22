module

public import XXZ.DecayModel
public import XXZ.MirrorY
public import XXZ.TimeOrbit
public import XXZ.PureLinks

/-!
# The physical transverse kernel in a source-selected limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}
variable {X : Type} [Fintype X]

def k (ω : State) (x : Cell) : ℝ := (spatialW ω x).re / 4

theorem k_eq (ω : State) : k ω = Instrument.transverseKernel (phase Complex.I ω) := by
  funext x
  simp [k,spatialW,Instrument.transverseKernel,phase,rotate,wordPhase]
  ring

theorem W_expand (ψ : Wave X) (T : Op X) (i j : X) :
    ev ψ (W i * T * W j) =
      ev ψ (ladder i false * T * ladder j true) + ev ψ (ladder i true * T * ladder j false) -
        ev ψ (ladder i false * T * ladder j false) - ev ψ (ladder i true * T * ladder j true) := by
  rw [W,W,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,ev_smul]
  simp only [Matrix.sub_mul,Matrix.mul_sub,ev_sub]
  ring

theorem uniform_eval {ψ : Wave (Site L)} (hu : UniformWave ψ) (x y : Cell) :
    ev ψ (W (project L x) * W (project L y)) = spatialW (inBox L ψ) (y-x) := by
  have he (b c : Bool) :
      ev ψ (ladder (project L x) b * ladder (project L y) c) = inBox L ψ [(0,b),(y-x,c)] := by
    have hs := hu.word (project L x) [(0,b),(project L (y-x),c)]
    simpa [inBox,pureMoments,← project_add] using hs
  have hh := W_expand ψ 1 (project L x) (project L y)
  simp only [mul_one,he] at hh
  exact hh

theorem tend (a : Series t K μ ω) (x : Cell) :
    Tendsto (fun i => spatialW (a.p i).state x) atTop (𝓝 (spatialW ω x)) := by
  have hc : Continuous (fun v => spatialW v x) := by unfold spatialW; fun_prop
  exact (hc.tendsto _).comp a.tends

theorem k_tend (a : Series t K μ ω) (x : Cell) :
    Tendsto (fun i => k (a.p i).state x) atTop (𝓝 (k ω x)) :=
  (re_limit (tend a x)).div_const 4

theorem k_norm (ha : ∀ i, PureField (a.p i)) (hr : Zone t K) (x : Cell) :
    ‖spatialW ω x‖ = 4 * k ω x := by
  have he (i : ℕ) : ‖spatialW (a.p i).state x‖ = (spatialW (a.p i).state x).re := by
    let p := a.p i
    have hy := uniform_eval p.uniform 0 x
    rw [sub_zero] at hy
    have hh := Upper.W_corr p.real Upper.fixed_one (project p.L 0) (project p.L x)
    rw [mul_one,hy] at hh
    have hv := Upper.corrY_nonneg ((ha i).stable hr.pos hr.bound) p.real (Upper.Flow.one _)
      (project p.L 0) (project p.L x)
    change ‖spatialW (inBox p.L p.v) x‖ = _
    rw [show (a.p i).state = inBox p.L p.v from rfl,hh,Complex.norm_real,Real.norm_of_nonneg hv,
      Complex.ofReal_re]
  have hy := tendsto_nhds_unique ((tend a x).norm.congr he) (re_limit (tend a x))
  unfold k
  linarith

end XY.Square.Decay
