module

public import XXZ.DecayTime
public import XY.Variation

/-!
# A position-dependent exchange between two XY copies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.PairDrive

open Finset Matrix Selection Pulse.Iso

variable {t μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t 0 μ} {a : Series t 0 μ ω}
  {ψ v : Wave (Site L)} {I O : Type} [Fintype I] [Fintype O]

def probe (L : ℕ) (t : ℝ) (b : Bool) (d : Site L → ℝ) :=
  ∑ x : Site L, (t:ℂ) • stir x b 0 (-d x)

def price (L : ℕ) (t : ℝ) (b : Bool) (d : Site L → ℝ) :=
  ∑ x : Site L, (t:ℂ) • curvature x b 0 (-d x)

theorem deformation (ht : 0 ≤ t) (hh : 0 ≤ h) (μ E : ℝ) (b : Bool) (d : Site L → ℝ) :
    Deforms (foldOp (lift2 (gapOp t 0 μ h E L))) (foldOp (probe L t b d))
      (foldOp (price L t b d)) := by
  rw [gapOp,fieldOp,zero_H,lift2_sub,lift2_sub,fold_sub,fold_sub,sub_eq_add_neg,sub_eq_add_neg]
  refine Deforms.plus_static (Deforms.plus_static ?_ (deform_field (Site L) hh)) ?_
  · rw [XY.hamiltonian,lift2_sum,fold_sum,probe,price,fold_sum,fold_sum]
    apply deform_sum
    intro x _
    rw [lift2_sub,fold_sub,sub_eq_add_neg]
    exact (deform_both x b 0 (-d x) ht).plus_static (deform_density x μ)
  rw [lift2_smul,lift2_one,fold_smul,fold_add,fold_one,smul_add,neg_add,
    ← neg_smul,← Complex.ofReal_neg]
  exact (deform_constant (-E)).plus_static (deform_constant (-E))

theorem estimate (hg : FieldGround t 0 μ h E L ψ) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (b : Bool) (d : Site L → ℝ) (v : Wave (Site L)) :
    2 * (br (tensorWave v ψ) (probe L t b d *ᵥ tensorWave ψ ψ)).re -
        (ev v (gapOp t 0 μ h E L)).re ≤
      (ev (tensorWave ψ ψ) (price L t b d)).re / 2 := by
  have hp := deformation_pos (mixers_unit _) (deformation ht hh μ E b d)
    (ev_lift2_nonneg hg.lower)
  have hb : (probe L t b d).IsHermitian := by
    simp only [IsHermitian,probe,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,(stir_hermitian _ _ _ _).eq]
  have he := hp.hessian (by rw [ev_lift2 _ ψ hg.unit,hg.ev_zero,mul_zero,Complex.zero_re])
    hb (tensorWave v ψ)
  rw [← br_ev,br_lift2,br_self ψ,hg.unit,Complex.ofReal_one,mul_one,br_ev,br_ev,
    hg.ev_zero,mul_zero,add_zero] at he
  exact he

theorem price_le (hu : UniformWave ψ) (hn : mass ψ = 1) (ht : 0 ≤ t) (b : Bool)
    (d : Site L → ℝ) :
    (ev (tensorWave ψ ψ) (price L t b d)).re / 2 ≤ 2*t * ∑ x, (d x)^2 := by
  have hb : axisPair ψ b ≤ 1 :=
    (Complex.re_le_norm _).trans (inBox_bound hn [(0,true),(step b,false)])
  simp only [price,ev_sum,ev_smul,Complex.re_sum,Complex.re_ofReal_mul,hu.curve_ev hn,
    neg_sq,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero,zero_mul,add_zero,div_le_iff₀ (by norm_num
      : (0:ℝ) < 2),Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun x _ => by
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg ht (sq_nonneg (d x)))]

end XY.Square.PairDrive
