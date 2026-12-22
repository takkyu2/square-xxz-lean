module

public import XXZ.NearPhase
public import XXZ.DecayHeat

/-!
# The antisymmetric part of a transition amplitude in the light cone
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

theorem Far.swap (hf : Far y n x) : Far x n y := by
  intro z h
  have hp : project L (-z) = -project L z := by
    apply eq_neg_of_add_eq_zero_left
    rw [← project_add,neg_add_cancel,project_zero]
  have he := hf (-z) (by rw [← h,hp,add_neg_cancel_right])
  simpa using he

def signal (H : Op X) (u v : Wave X) (s : ℝ) :=
  (br u (exp (s • (Complex.I • H)) *ᵥ v)).im

theorem signal_le (hg : FieldGround t K μ h E L ψ) (hh : |h| ≤ 1)
    (hf : Far y n x) (hs : 0 ≤ s) :
    |signal (gapOp t K μ h E L) (W x *ᵥ ψ) (W y *ᵥ ψ) s| ≤ Real.exp (speed t K μ*s-n) := by
  let H := gapOp t K μ h E L
  let U := generator t K μ h E L
  let V := motion U (W y) s
  have ha : Uᴴ = -U := gen_adj ..
  have hv : Vᴴ = V := by
    simp only [V,motion,conjTranspose_mul,← Matrix.exp_conjTranspose,conjTranspose_smul,
      star_trivial,conjTranspose_neg,ha,neg_neg,(Ray.W_h _).eq,Matrix.mul_assoc]
  let A := adOp (W x) V
  have hA : Upper.Small A ‖A‖ := fun w => Pulse.mass_bound w A
  have hb := (Complex.abs_im_le_norm _).trans (hA.ev_le hg.unit)
  rw [abs_of_nonneg (norm_nonneg _)] at hb
  have hc := hb.trans (propagate hh t K μ E y n s hs (spin_support x) hf hf)
  have hz : exp (s • -U) *ᵥ ψ = ψ := by
    rw [show U = Complex.I • H from rfl,← neg_smul,← Complex.coe_smul,smul_smul]
    exact fixed (gap_hermitian ..) hg.zero _
  have he : ev ψ (V * W x) = conj (ev ψ (W x * V)) := by
    rw [← ev_adjoint,conjTranspose_mul,hv,(Ray.W_h _).eq]
  have hi : ev ψ (W x * V) = br (W x *ᵥ ψ) (exp (s • U) *ᵥ (W y *ᵥ ψ)) := by
    rw [br_adj,(Ray.W_h _).eq,← br_ev,← mulVec_mulVec]
    unfold V
    rw [motion,← mulVec_mulVec,hz,← mulVec_mulVec]
  rw [show A = W x * V - V * W x from rfl,ev_sub,he,hi,Complex.sub_im,Complex.conj_im,
    sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  exact hc.trans (by rw [mul_assoc]; gcongr; exact mul_le_of_le_one_left (by positivity) (w_le _))

def cross (hH : H.IsHermitian) (u v : Wave X) (i : Config X) : ℝ :=
  (conj (br (mode hH i) u) * br (mode hH i) v).re

theorem signal_sum (hH : H.IsHermitian) (u v : Wave X) (s : ℝ) :
    signal H u v s + signal H v u s =
      2 * ∑ i, cross hH u v i * Real.sin (s*hH.eigenvalues i) := by
  simp only [signal,← Complex.coe_smul,smul_smul,complex_spectrum hH,paired,
    Complex.im_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (s:ℂ) * Complex.I * (hH.eigenvalues i:ℂ) =
    ((s*hH.eigenvalues i:ℝ):ℂ)*Complex.I by rw [Complex.ofReal_mul]; ring]
  simp only [cross,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.exp_ofReal_mul_I_im]
  ring

theorem cone_sum (hg : FieldGround t K μ h E L ψ) (hh : |h| ≤ 1)
    (hf : Far y n x) (s : ℝ) (hs : 0 ≤ s) :
    |∑ i, cross (gap_hermitian t K μ h E L) (W x *ᵥ ψ) (W y *ᵥ ψ) i *
        Real.sin (s*(gap_hermitian t K μ h E L).eigenvalues i)| ≤
      Real.exp (speed t K μ*s-n) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  rw [← abs_of_pos (show (0:ℝ)<2 by norm_num),← abs_mul,← signal_sum,abs_of_pos
    (show (0:ℝ)<2 by norm_num),two_mul]
  exact (abs_add_le ..).trans (add_le_add (signal_le hg hh hf hs) (signal_le hg hh hf.swap hs))

end XY.Square.Near
