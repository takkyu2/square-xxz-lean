module

public import XXZ.TowerEdge

/-!
# Norm estimates for the averaged lowering operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}

theorem wide_adj (L R : ℕ) : (wide L R false)ᴴ = wide L R true := by
  simp only [wide,collective,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_sum,ladder_adj,Bool.not_false]

theorem scale_norm (R : ℕ) (P : Op X) : ‖(((volume R)⁻¹:ℝ) : ℂ) • P‖ = ‖P‖ / volume R := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos R)),
    inv_mul_eq_div]

theorem sum_bound (F : Site R → Op X) (hF : ∀ x, ‖F x‖ ≤ C) :
    ‖∑ x, F x‖ ≤ volume R * C := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun x _ => hF x).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem single (L R : ℕ) (t K μ : ℝ) (hh : |h| ≤ 1) :
    ‖adOp (wide L R false) (fieldOp t K μ h L)‖ ≤ 8*magnitude t K μ := by
  rw [wide,smul_ad,scale_norm,div_le_iff₀ (volume_pos R),collective,sum_ad,mul_comm]
  exact sum_bound _ (fun _ => edge_first _ _ _ hh _ _)

theorem normal (hi : Function.Injective (Pin.windowMap L R)) :
    ‖adOp (wide L R false)ᴴ (wide L R false)‖ ≤ 2 / volume R := by
  rw [wide_adj,wide,wide,smul_ad,ad_smul,scale_norm,scale_norm,div_le_div_iff_of_pos_right
    (volume_pos R),div_le_iff₀ (volume_pos R),mul_comm]
  unfold collective
  rw [ad_sum]
  exact sum_bound _ (fun _ => ad_collective hi true _ false)

theorem multiple (hi : Function.Injective (Pin.windowMap L R)) (t K μ : ℝ) (hh : |h| ≤ 1) :
    ‖adOp (wide L R false)ᴴ (adOp (wide L R false) (fieldOp t K μ h L))‖ ≤
      32*magnitude t K μ / volume R := by
  rw [wide_adj,wide,wide,smul_ad,smul_ad,ad_smul,scale_norm,scale_norm,
    div_le_div_iff_of_pos_right (volume_pos R),div_le_iff₀ (volume_pos R),mul_comm]
  unfold collective
  rw [sum_ad _ _ (fieldOp t K μ h L),ad_sum]
  exact sum_bound _ (fun _ => edge_second t K μ hh _ false true hi)


theorem total (hg : FieldGround t K μ h E L ψ)
    (hi : Function.Injective (Pin.windowMap L R)) (hh : |h| ≤ 1) (c : ℝ) (n : ℕ) :
    (ev (geom (wide L R false) c n *ᵥ ψ) (gapOp t K μ h E L)).re ≤
      48 * magnitude t K μ * budget c n ^ 2 / volume R := by
  apply (price hg (wide_norm ..) c n).trans
  have hm := mul_le_mul (normal hi) (single L R t K μ hh) (norm_nonneg _)
    (div_nonneg (by norm_num) (volume_pos R).le)
  apply (mul_le_mul_of_nonneg_left (add_le_add (multiple hi t K μ hh) hm)
    (sq_nonneg (budget c n))).trans_eq
  ring

end XY.Square.Tower
