module

public import XXZ.NearSignal
public import XXZ.NearEnergy

/-!
# Common energy and heat bounds for two translated probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso NormedSpace
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

variable {u v : Wave X} {H : Op X} {x y : Site L} {ψ : Wave (Site L)}

theorem shift_kernel {e : Equiv.Perm X} (ha : MovesOp e A A) (s : ℝ) :
    MovesOp e (Upper.kernel A s) (Upper.kernel A s) := by
  let B := (-(s:ℂ)) • A
  have hb : MovesOp e B B := ha.smul _
  intro v
  have hl : Continuous (fun M : Op X => M *ᵥ move e v) := by unfold Matrix.mulVec dotProduct; fun_prop
  have hr : Continuous (fun M : Op X => move e (M *ᵥ v)) := by
    unfold move Matrix.mulVec dotProduct
    fun_prop
  have hu := expSeries_hasSum_exp (𝕂 := ℂ) B
  refine tendsto_nhds_unique (((hl.tendsto _).comp hu).congr ?_) ((hr.tendsto _).comp hu)
  intro S
  simp only [Function.comp_apply,Matrix.sum_mulVec,expSeries_apply_eq]
  funext σ
  simp only [move,Finset.sum_apply]
  exact sum_congr rfl fun i _ => congrFun (((hb.pow i).smul (i.factorial:ℂ)⁻¹) v) σ

theorem shift_w (e : Equiv.Perm X) (i : X) : MovesOp e (W i) (W (e i)) := by
  have h (b : Bool) : MovesOp e (ladder i b) (ladder (e i) b) := by
    simpa using MovesOp.word e [(i,b)]
  exact ((h false).sub (h true)).smul _

theorem heat (hu : UniformWave ψ) (t K μ h E s : ℝ) (x : Site L) :
    (∑ i, ‖br (mode (gap_hermitian t K μ h E L) i) (W x *ᵥ ψ)‖^2 *
        Real.exp (-s*(gap_hermitian t K μ h E L).eigenvalues i)) =
      (ev ψ (W 0 * Upper.kernel (gapOp t K μ h E L) s * W 0)).re := by
  rw [← Upper.kernel_ev,← br_ev,br_adj,(Ray.W_h _).eq,mulVec_mulVec,mulVec_mulVec,
    br_ev]
  have he := shift_kernel (move_gap (translation_steps L x) t K μ h E) s
  have hw : MovesOp (Equiv.addLeft x) (W 0) (W x) := by
    simpa using shift_w (Equiv.addLeft x) 0
  have hp := ((hw.mul he).mul hw).expectation ψ
  rw [← translate,hu] at hp
  rw [hp]

theorem cost (hg : FieldGround t K μ h E L ψ) (hh : |h| ≤ 1) (x : Site L) :
    (∑ i, ‖br (mode (gap_hermitian t K μ h E L) i) (W x *ᵥ ψ)‖^2 *
      (gap_hermitian t K μ h E L).eigenvalues i) ≤ 16*magnitude t K μ := by
  rw [← resolve_ev,resolve_eq]
  simpa [Instrument.mode,ite_pow] using bill hg hh (fun i => if i=x then 1 else 0)

def weights (hH : H.IsHermitian) (u v : Wave X) (i : Config X) :=
  (‖br (mode hH i) u‖^2 + ‖br (mode hH i) v‖^2)/2

theorem domination (hH : H.IsHermitian) (u v : Wave X) (i : Config X) :
    |cross hH u v i| ≤ weights hH u v i := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  unfold weights
  nlinarith [sq_nonneg (‖br (mode hH i) u‖ - ‖br (mode hH i) v‖)]

theorem cross_sum (hH : H.IsHermitian) (u v : Wave X) :
    ∑ i, cross hH u v i = (br u v).re := by
  have he := paired hH (fun _ => 1) u v
  simp only [resolve_one,one_mulVec,mul_one] at he
  rw [he,Complex.re_sum]
  rfl

end XY.Square.Near
