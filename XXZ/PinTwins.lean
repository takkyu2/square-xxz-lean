module

public import XXZ.PinLens

/-!
# Opposite imaginary perturbations eliminate phase ambiguity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {P : ℂ → ℂ → ℂ}

def axis (P : ℂ → ℂ → ℂ) (z u : ℂ) := P (z.im*u) ((z⁻¹).im*u)
def twins (P : ℂ → ℂ → ℂ) (z u : ℂ) := axis P z u * axis P z (-u)
def width (C : ℝ) (z : ℂ) := C*(|z.im|+|(z⁻¹).im|)

theorem Lens.twins_diff (h : Lens P β C ε) (z : ℂ) : Differentiable ℂ (twins P z) := by
  have hd : Differentiable ℂ (axis P z) := differentiableOn_univ.mp
    (h.analytic (by fun_prop) (by fun_prop))
  exact hd.mul (hd.comp differentiable_id.neg)

theorem Lens.axis_upper (h : Lens P β C ε) (z w : ℂ) :
    ‖axis P z w‖ ≤ Real.exp (β*(width C z*|w.re| + ε)) := by
  apply (h.up _ _).trans
  simp only [Complex.re_ofReal_mul,abs_mul,width,add_mul,mul_assoc,le_refl]

theorem Lens.axis_lower (h : Lens P β C ε) (z : ℂ) (x : ℝ) :
    Real.exp (β*(-width C z*|x| - ε)) ≤ ‖axis P z x‖ := by
  simpa only [Complex.ofReal_mul,abs_mul,width,add_mul,mul_assoc,neg_mul,axis]
    using h.low (z.im*x) ((z⁻¹).im*x)

theorem Lens.lift (h : Lens P β C ε) (hr : 0 < r) (hz : z ∈ right) :
    ‖axis P z (r*Complex.I)‖ ≤ ‖path P r z‖ := by
  have hh := h.gain ((r:ℂ)*z) ((r:ℂ)*z⁻¹)
    (by rw [Complex.re_ofReal_mul]; exact mul_nonneg hr.le (le_of_lt hz))
    (by rw [Complex.re_ofReal_mul]; exact mul_nonneg hr.le (le_of_lt (reciprocal hz)))
  rw [Complex.im_ofReal_mul,Complex.im_ofReal_mul,mul_comm r,mul_comm r] at hh
  simpa only [axis,path,Complex.ofReal_mul,mul_assoc] using hh

theorem Lens.double_gain (h : Lens P β C ε) (hr : 0 < r) (hz : z ∈ right) :
    ‖twins P z (r*Complex.I)‖ ≤ ‖path P r z‖ * ‖path P r (conj z)‖ := by
  have he : axis P z (-(r*Complex.I)) = axis P (conj z) (r*Complex.I) := by
    simp [axis,← map_inv₀]
  rw [twins,norm_mul,he]
  exact mul_le_mul (h.lift hr hz) (h.lift hr (show conj z ∈ right from hz))
    (norm_nonneg _) (norm_nonneg _)

end XY.Square.Pin
