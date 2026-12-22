module

public import XXZ.PinTwins

/-!
# Selecting a radius with small combined cost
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

theorem Lens.twins_up (h : Lens P β C ε) (he : ε ≤ E) (z : ℂ) :
    ∀ w : ℂ, 0 ≤ w.re → ‖twins P z w‖ ≤ Real.exp (2*β*(width C z*w.re + E)) := by
  intro w hw
  rw [twins,norm_mul]
  apply (mul_le_mul (h.axis_upper z w) (h.axis_upper z (-w))
    (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Complex.neg_re,abs_neg,abs_of_nonneg hw,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he h.big.le]

theorem Lens.twins_low (h : Lens P β C ε) (he : ε ≤ E) (z : ℂ) :
    ∀ x : ℝ, 0 < x → Real.exp (2*β*(-width C z*x-E)) ≤ ‖twins P z x‖ := by
  intro x hx
  rw [twins,norm_mul,← Complex.ofReal_neg]
  apply le_trans _ (mul_le_mul (h.axis_lower z x) (h.axis_lower z (-x))
    (Real.exp_pos _).le (norm_nonneg _))
  rw [← Real.exp_add,abs_neg,abs_of_pos hx,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he h.big.le]

theorem relief (hc : 0 ≤ C) (ha : 0 < a) (hz : z ∈ right) :
    ∃ d E : ℝ, 0 < d ∧ 0 < E ∧ ∀ {P : ℂ → ℂ → ℂ} {β ε},
      Lens P β C ε → ε ≤ E → ∃ r ∈ Set.Icc d 1, -2*a ≤ cost P β r z + cost P β r (conj z) := by
  obtain ⟨d,E,hd,he,hh⟩ := escape ha (show 0 ≤ width C z by unfold width; positivity)
  refine ⟨d,E,hd,he,?_⟩
  intro P β ε h hv
  have hb := h.big
  obtain ⟨r,hr,hg⟩ := hh (show 0 < 2*β by positivity) (h.twins_diff z) (h.twins_up hv z)
    (h.twins_low hv z)
  have hp := hd.trans_le hr.1
  have hu := hg.le.trans (h.double_gain hp hz)
  have h₁ := norm_pos_iff.mpr (h.nz hp hz)
  have h₂ := norm_pos_iff.mpr (h.nz hp (show conj z ∈ right from hz))
  rw [← Real.le_log_iff_exp_le (mul_pos h₁ h₂),Real.log_mul h₁.ne' h₂.ne'] at hu
  refine ⟨r,hr,?_⟩
  rw [cost,cost,← add_div,le_div_iff₀ (by positivity)]
  linarith only [hu,mul_pos hb he]

end XY.Square.Pin
