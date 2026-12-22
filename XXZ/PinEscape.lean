module

public import XXZ.PinScreen

/-!
# An imaginary ordinate with arbitrarily small linear loss
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

theorem sliver (ha : 0 < a) (hc : 0 ≤ C) :
    ∃ d ε x : ℝ, 0 < d ∧ 0 < ε ∧ 0 < x ∧ (x:ℂ) ∈ port ∧
      a*d+ε < (-C*x-ε)+(screen a C x).re := by
  let x := Real.exp (-(16+(16*C+8)/a))
  have hx : 0 < x := Real.exp_pos _
  have hx' : x < 1 := Real.exp_lt_one_iff.mpr (by
    exact neg_lt_zero.mpr (by positivity))
  have he : Real.log x = -(16+(16*C+8)/a) := Real.log_exp _
  refine ⟨x/(4*a),x/4,x,by positivity,by positivity,hx,⟨hx,?_⟩,?_⟩
  · change ‖(x:ℂ)‖ < 1
    simpa only [Complex.norm_real,Real.norm_of_nonneg hx.le] using hx'
  rw [screen_re,arc_real hx,Complex.ofReal_re,he]
  field_simp
  nlinarith only [hx,mul_nonneg ha.le (sq_nonneg x)]

theorem escape (ha : 0 < a) (hc : 0 ≤ C) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧
    ∀ {β : ℝ} {F : ℂ → ℂ}, 0 < β → Differentiable ℂ F →
      (∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ Real.exp (β*(C*z.re + ε))) →
      (∀ x : ℝ, 0 < x → Real.exp (β*(-C*x-ε)) ≤ ‖F x‖) →
      ∃ r ∈ Set.Icc d 1, Real.exp (β*(-a*r+ε)) < ‖F (r*Complex.I)‖ := by
  obtain ⟨d,ε,x,hd,he,hx,hp,h⟩ := sliver ha hc
  refine ⟨d,ε,hd,he,?_⟩
  intro β F hb hf hu hl
  by_contra! hn
  have hs (z : ℂ) (hz : z.re = 0) (h₁ : d ≤ z.im) (h₂ : z.im ≤ 1) :
      ‖F z‖ ≤ Real.exp (β*(-a*z.im+ε)) := by
    have hh := hn z.im ⟨h₁,h₂⟩
    rwa [show (z.im:ℂ)*Complex.I=z by apply Complex.ext <;> simp [hz]] at hh
  have hb' := (mul_le_mul_of_nonneg_right (hl _ hx) (Real.exp_pos _).le).trans
    (screen_upper ha hd.le hb hf hu hs hp)
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add] at hb'
  exact (not_lt_of_ge hb') (mul_lt_mul_of_pos_left h hb)

end XY.Square.Pin
