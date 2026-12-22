module

public import XXZ.TowerPolynomial

/-!
# Double commutators of finite geometric polynomials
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

theorem flip (A B : Op X) : ‖adOp A B‖ = ‖adOp B A‖ := by
  rw [adOp,adOp,norm_sub_rev]

theorem twice (ha : ‖A‖ ≤ 1) (H B : Op X) (c : ℝ) (n : ℕ) :
    ‖adOp B (adOp (geom A c n) H)‖ ≤
      budget c n * (‖adOp B (adOp A H)‖ + ‖adOp B A‖*‖adOp A H‖) := by
  induction n with
  | zero => simp [adOp,geom,budget]; positivity
  | succ n ih =>
    rw [geom,budget,linear_ad,show adOp 1 H = 0 by simp [adOp],zero_add,smul_ad,
      product_ad,ad_smul,ad_linear,ad_product,ad_product,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have h₁ := (norm_mul_le (adOp B (adOp A H)) _).trans
      (mul_le_mul_of_nonneg_left (geom_norm ha c n) (norm_nonneg _))
    have hh : ‖adOp B (geom A c n)‖ ≤ budget c n * ‖adOp B A‖ := by
      rw [flip B,flip B A]
      exact comm ha B c n
    have h₂ := (norm_mul_le (adOp A H) _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
    have h₃ := (norm_mul_le (adOp B A) _).trans
      (mul_le_mul_of_nonneg_left (comm ha H c n) (norm_nonneg _))
    have h₄ := (norm_mul_le A _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans ih)
    have h₅ := (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add h₁ h₂)) ((norm_add_le ..).trans (add_le_add h₃ h₄)))
    have hn := mul_nonneg (abs_nonneg c) (budget_nn c n)
    have hp := mul_nonneg (norm_nonneg (adOp B A)) (norm_nonneg (adOp A H))
    have hq := norm_nonneg (adOp B (adOp A H))
    linarith only [mul_le_mul_of_nonneg_left h₅ (abs_nonneg c),hp,hq,mul_nonneg hn hp,
      mul_nonneg hn hq]

theorem bound (ha : ‖A‖ ≤ 1) (H : Op X) (c : ℝ) (n : ℕ) :
    ‖adOp (geom A c n)ᴴ (adOp (geom A c n) H)‖ ≤
      (budget c n)^2 * (‖adOp Aᴴ (adOp A H)‖ + ‖adOp Aᴴ A‖*‖adOp A H‖) := by
  have hh : ‖Aᴴ‖ ≤ 1 := by rw [← star_eq_conjTranspose,norm_star]; exact ha
  rw [adj,sq,mul_assoc]
  exact (comm hh _ c n).trans (mul_le_mul_of_nonneg_left (twice ha H Aᴴ c n) (budget_nn c n))

end XY.Square.Tower
