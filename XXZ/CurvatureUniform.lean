module

public import XXZ.CurvatureSlope

/-!
# Uniformly analytic real line restrictions and directional derivatives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : E → ℝ} {X Y Z : E}

def Uniform (A : E → ℝ) := ∀ Y : E, ∃ a c : ℝ, 0 < c ∧ ∀ X : E,
  ∃ f, Smooth a f ∧ ∀ t : ℝ, |t| < 1/2 → A (X + t • c • Y) = (f t).re

def partialAt (A : E → ℝ) (X Y : E) := deriv (fun t : ℝ => A (X + t • Y)) 0

theorem restore (hc : 0 < c) (hf : Smooth a f)
    (he : ∀ t : ℝ, |t| < 1/2 → A (X + t • c • Y) = (f t).re) :
    HasDerivAt (fun t : ℝ => A (X + t • Y)) ((deriv f 0).re / c) 0 := by
  have hd : HasDerivAt f (deriv f 0) (((0:ℝ)/c:ℝ):ℂ) := by
    rw [zero_div,Complex.ofReal_zero]
    exact (hf.diff.differentiableAt (small_open.mem_nhds Response.small_zero)).hasDerivAt
  have hh := hd.real_of_complex.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const c)
  rw [← mul_div_assoc,mul_one] at hh
  refine hh.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => t/c) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).div_const c
  filter_upwards [ht.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with t h
  simpa only [Function.comp_apply,smul_smul,div_mul_cancel₀ _ hc.ne'] using he (t/c) h

theorem Uniform.diff (h : Uniform A) (X Y : E) :
    HasDerivAt (fun t : ℝ => A (X + t • Y)) (partialAt A X Y) 0 := by
  obtain ⟨a,c,hc,h⟩ := h Y
  obtain ⟨f,hf,he⟩ := h X
  exact (restore hc hf he).differentiableAt.hasDerivAt

theorem Uniform.error (h : Uniform A) (Y : E) :
    ∃ r C : ℝ, 0 < r ∧ ∀ X : E, ∀ t : ℝ, t ≠ 0 → |t| < r →
      |(A (X + t • Y) - A X)/t - partialAt A X Y| ≤ C*|t| := by
  obtain ⟨a,c,hc,h⟩ := h Y
  refine ⟨c/2,4*(4*a)/c^2,by positivity,?_⟩
  intro X t ht hu
  obtain ⟨f,hf,he⟩ := h X
  have hz : |t/c| < 1/2 := by
    rw [abs_div,abs_of_pos hc,div_lt_iff₀ hc]
    linarith
  have hh := secant hf hz (div_ne_zero ht hc.ne')
  rw [← he _ hz,← Complex.ofReal_zero,← he 0 (by norm_num),zero_smul,add_zero,
    smul_smul,div_mul_cancel₀ _ hc.ne',abs_div,abs_of_pos hc] at hh
  rw [partialAt,(restore hc hf he).deriv]
  convert div_le_div_of_nonneg_right hh hc.le using 1
  · conv_rhs => rhs; rw [← abs_of_pos hc]
    rw [← abs_div,Complex.ofReal_zero]
    congr 1
    field_simp
  · ring

end XY.Square.Curvature
