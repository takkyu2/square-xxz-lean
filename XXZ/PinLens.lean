module

public import XXZ.PinReflect
public import XXZ.PinEscape

/-!
# Holomorphic readings and simultaneous rescaling of two sources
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

def Read (P : ℂ → ℂ → ℂ) (β : ℝ) (z w : ℂ) := Real.log ‖P z w‖ / β

structure Lens (P : ℂ → ℂ → ℂ) (β C ε : ℝ) : Prop where
  big : 0 < β
  bound : 0 ≤ C
  loose : 0 ≤ ε
  analytic : ∀ {U : Set ℂ} {f g : ℂ → ℂ}, DifferentiableOn ℂ f U →
    DifferentiableOn ℂ g U → DifferentiableOn ℂ (fun z => P (f z) (g z)) U
  alive : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → P z w ≠ 0
  up : ∀ z w : ℂ, ‖P z w‖ ≤ Real.exp (β*(C*(|z.re|+|w.re|)+ε))
  low : ∀ x y : ℝ, Real.exp (β*(-C*(|x|+|y|)-ε)) ≤ ‖P x y‖
  gain : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re →
    ‖P (z.im*Complex.I) (w.im*Complex.I)‖ ≤ ‖P z w‖

def path (P : ℂ → ℂ → ℂ) (r : ℝ) (z : ℂ) := P (r*z) (r*z⁻¹)
def cost (P : ℂ → ℂ → ℂ) (β r : ℝ) (z : ℂ) := Real.log ‖path P r z‖ / (β*r)

theorem Lens.nz (h : Lens P β C ε) (hr : 0 < r) (hz : z ∈ right) : path P r z ≠ 0 := by
  unfold path
  apply h.alive <;> rw [Complex.re_ofReal_mul]
  · exact mul_nonneg hr.le (le_of_lt hz)
  exact mul_nonneg hr.le (le_of_lt (reciprocal hz))

theorem Lens.cost (h : Lens P β C ε) (hr : 0 < r) (hz : z ∈ right) :
    Pin.cost P β r z ≤ C*(|z.re|+|(z⁻¹).re|)+ε/r := by
  have h₀ := h.big
  rw [Pin.cost,div_le_iff₀ (by positivity),Real.log_le_iff_le_exp (norm_pos_iff.mpr (h.nz hr hz))]
  apply (h.up _ _).trans
  simp only [Complex.re_ofReal_mul,abs_mul,abs_of_pos hr]
  rw [Real.exp_le_exp]
  apply le_of_eq
  field_simp

theorem Lens.power (h : Lens P β C ε) (hr : 0 < r) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧
      ∀ z ∈ right, ‖F z‖ = Real.exp (Pin.cost P β r z) := by
  have hi : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) right :=
    differentiableOn_id.inv (fun z hz he => by simp [he,right] at hz)
  have hd : DifferentiableOn ℂ (path P r) right :=
    h.analytic (by fun_prop) (hi.const_mul _)
  simpa only [zero_add,add_zero,inv_mul_eq_div,Pin.cost] using
    exponential_power hd (fun z hz => h.nz hr hz) (β*r)⁻¹ 0

end XY.Square.Pin
