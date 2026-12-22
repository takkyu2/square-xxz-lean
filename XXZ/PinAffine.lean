module

public import XXZ.PinMeter

/-!
# Monotonicity for individual ladder pulses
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

theorem affine {p q : ℂ} (h : ∀ z : ℂ, 0 ≤ z.re → p + z*q ≠ 0) :
    ‖p‖ ≤ ‖p+q‖ := by
  by_cases hq : q = 0
  · simp [hq]
  have hu : 0 ≤ (p/q).re := by
    by_contra! hh
    exact h (-(p/q)) (by simpa using hh.le) (by rw [neg_mul,div_mul_cancel₀ _ hq,add_neg_cancel])
  have hv : ‖p/q‖ ≤ ‖p/q+1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    linarith
  simpa only [← norm_mul,add_mul,one_mul,div_mul_cancel₀ _ hq] using
    mul_le_mul_of_nonneg_right hv (norm_nonneg q)

theorem Meter.increase (h : Meter φ C) (hu : Good U) (hv : Good V) (i : X) (b : Bool)
    (hs : 0 ≤ s) :
    ‖φ (U*V)‖ ≤ ‖φ (U * exp (s • (Complex.I • signed i b)) * V)‖ := by
  let T := Complex.I • ((s:ℂ) • signed i b)
  have he : s • (Complex.I • signed i b) = T := by rw [← Complex.coe_smul,smul_comm]
  have hn : T * T = 0 := by cases b <;> simp [T,signed,ladder_nilpotent]
  have hh (z : ℂ) (hz : 0 ≤ z.re) : Good (1 + z • T) := by
    unfold T
    rw [smul_smul]
    exact (ladder_line i b hs).good _ (by simpa)
  rw [he,exp_nil hn,mul_add,mul_one,add_mul,map_add]
  apply affine
  intro z hz
  have hl := h.alive ((hu.mul (hh z hz)).mul hv)
  simpa only [mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,map_add,map_smul,
    smul_eq_mul] using hl

end XY.Square.Pin
