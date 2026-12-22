module

public import XXZ.WallGauge

/-!
# Weighted matrix calculus for incoming and outgoing amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

def scale (f : Index ι → ℝ) (hf : ∀ A, 0 < f A) : Mat ι →ₐ[ℂ] Mat ι := by
  let g (M : Mat ι) := Matrix.of fun A C => M A C * ((f C:ℂ) / (f A:ℂ))
  have hn (A) : (f A:ℂ) ≠ 0 := by exact_mod_cast (hf A).ne'
  let r : Mat ι →+* Mat ι := {
    toFun := g
    map_one' := by
      ext A C
      by_cases h : A = C <;> simp [g,Matrix.one_apply,h,hn]
    map_zero' := by ext; simp [g]
    map_add' := by intros; ext; simp [g,Matrix.add_apply,add_mul]
    map_mul' := by
      intros
      ext A C
      simp only [g,Matrix.mul_apply,of_apply,sum_mul]
      apply sum_congr rfl
      intro T _
      field_simp [hn] }
  exact AlgHom.mk' r (by
    intro c M
    change g (c • M) = c • g M
    ext
    simp [g,Matrix.smul_apply,mul_assoc])

theorem scaled (hf : ∀ A, 0 < w A) (M : Mat ι) (A C : Index ι) :
    ‖scale w hf M A C‖ = ‖M A C‖ * (w C / w A) := by
  change ‖M A C * ((w C:ℂ)/(w A:ℂ))‖ = _
  rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (hf C).le,
    Real.norm_of_nonneg (hf A).le]

theorem scale_exp (hf : ∀ A, 0 < w A) (M : Mat ι) :
    scale w hf (exp M) = exp (scale w hf M) :=
  NormedSpace.map_exp (scale w hf) (scale w hf).toLinearMap.continuous_of_finiteDimensional M

theorem scale_base (hf : ∀ A, 0 < w A) (M N : Mat ι) :
    scale w hf (changeBase M N) = changeBase (scale w hf M) (scale w hf N) := by
  simp only [changeBase,map_mul,scale_exp,map_neg]

theorem base_T (M N : Mat ι) : (changeBase M N)ᵀ = changeBase (-Mᵀ) Nᵀ := by
  simp only [changeBase,transpose_mul,← exp_transpose,transpose_neg,neg_neg,mul_assoc]

theorem cost_zero {A W : Mat ι} (ha : ‖A‖ ≤ 1/4) (hw : ‖W‖ ≤ 1) :
    ‖changeBase A W - W‖ ≤ 4 * ‖A‖ := by
  simpa [changeBase] using! cost_diff ha (B := 0) (by norm_num) (Commute.zero_right _) hw

theorem op_cap {M : Mat ι} {u : ℝ} (hu : 0 ≤ u) (hh : ∀ A, ∑ C, ‖M A C‖ ≤ u) :
    ‖M‖ ≤ u := by
  rw [linfty_opNorm_def]
  change _ ≤ (↑(⟨u,hu⟩ : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le_iff.mpr
  intro A _
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum,coe_nnNorm] using! hh A

end XY.Square.Walls
