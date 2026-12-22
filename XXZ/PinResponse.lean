module

public import XXZ.PinFeed

/-!
# Complex growth and real estimates for arbitrary transverse probes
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

def response (φ : Op X →L[ℂ] ℂ) (T A B : Op X) (β : ℝ) (z w : ℂ) :=
  φ (exp ((β:ℂ) • feed T A B z w))

theorem response_diff (φ : Op X →L[ℂ] ℂ) (T A B : Op X) (β : ℝ)
    {S : Set ℂ} (hf : DifferentiableOn ℂ F S) (hg : DifferentiableOn ℂ G S) :
    DifferentiableOn ℂ (fun z => response φ T A B β (F z) (G z)) S := by
  have hh : Differentiable ℂ (exp : Op X → Op X) :=
    fun z => (exp_analytic _).differentiableAt
  exact φ.differentiable.comp_differentiableOn (hh.comp_differentiableOn
    (show DifferentiableOn ℂ (fun z => (β:ℂ) • feed T A B (F z) (G z)) S by
      unfold feed; fun_prop))

theorem response_upper (h : Meter φ C) (ht : Base T) (ha : Probe A a) (hb : Probe B b)
    (hβ : 0 ≤ β) (z w : ℂ) :
    ‖response φ T A B β z w‖ ≤ Real.exp (β*price T A B z.re w.re + C) := by
  refine (h.upper _).trans (Real.exp_le_exp.mpr (add_le_add ?_ le_rfl))
  have hh := feed_herm ht ha hb z.re w.re
  rw [price,← peak_scaled hh hβ]
  have hu := herm_scaled hh β
  exact log_bound hu (peak_spec hu).1 (feed_part ht ha hb _ _ _)

theorem response_lower (h : Meter φ C) (ht : Base T) (ha : Probe A a) (hb : Probe B b)
    (hβ : 0 ≤ β) (x y : ℝ) :
    Real.exp (β*price T A B x y - C) ≤ ‖response φ T A B β x y‖ := by
  have hh := feed_herm ht ha hb x y
  rw [price,← peak_scaled hh hβ]
  exact h.lower (herm_scaled hh β)

theorem response_gain (h : Meter φ C) (ht : Base T) (ha : Probe A a) (hb : Probe B b)
    (hβ : 0 ≤ β) (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖response φ T A B β (z.im*Complex.I) (w.im*Complex.I)‖ ≤ ‖response φ T A B β z w‖ := by
  have he : (β:ℂ) • feed T A B z w =
      β • feed T A B (z.im*Complex.I) (w.im*Complex.I) +
        ((β*z.re) • A + (β*w.re) • B) := by
    simp only [feed,← Complex.coe_smul,Complex.ofReal_mul,eq_sub_iff_add_eq.mpr (Complex.re_add_im z),
      eq_sub_iff_add_eq.mpr (Complex.re_add_im w)]
    module
  unfold response
  rw [he,Complex.coe_smul]
  exact ((ha.push h (mul_nonneg hβ hz)).add (hb.push h (mul_nonneg hβ hw))).inc
    ((feed_ready ht ha hb (by simp) (by simp)).scale hβ)

end XY.Square.Pin
