module

public import XXZ.PinFuse

/-!
# Comparison constants independent of the strength of real fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

structure Meter (φ : Op X →L[ℂ] ℂ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  alive : ∀ {A : Op X}, Good A → φ A ≠ 0
  up : ∀ A : Op X, ‖φ A‖ ≤ Real.exp C * ‖A‖
  low : ∀ {A : Op X}, A.IsHermitian → ‖exp A‖ ≤ Real.exp C * ‖φ (exp A)‖

theorem meter (X : Type) [Fintype X] : ∃ φ : Op X →L[ℂ] ℂ, ∃ C : ℝ, Meter φ C := by
  have ht := ((test_cont X).continuousAt (x:=1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Iio 1))
  obtain ⟨r,hr,hl,hu⟩ := ((ht.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))).and
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one) : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r)
      self_mem_nhdsWithin)).exists
  rw [dist_eq_norm_sub] at hr
  let C := ‖test X r‖ + 2
  have he : C + 1 ≤ Real.exp C := Real.add_one_le_exp _
  refine ⟨test X r,C,⟨by unfold C; positivity,fun h => test_ne hl hu h,fun A =>
    ((test X r).le_opNorm A).trans (mul_le_mul_of_nonneg_right (by unfold C at he; linarith)
      (norm_nonneg _)),?_⟩⟩
  intro A ha
  have h₁ := ((test X r - test X 1).le_opNorm (exp A)).trans
    (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))
  rw [_root_.sub_apply,test_one] at h₁
  have h₂ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h₁)
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp C by
    unfold C at he; linarith [norm_nonneg (test X r)]) (norm_nonneg _))
  linarith only [h₂.1,trace_ge ha]

end XY.Square.Pin
