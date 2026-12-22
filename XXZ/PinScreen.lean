module

public import XXZ.PinBarrier

/-!
# A uniform one-sided boundary estimate by the maximum modulus principle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

def screen (a C : ℝ) (z : ℂ) := (a:ℂ)/8*arc z - C*z

theorem screen_re : (screen a C z).re = a/8*(arc z).re-C*z.re := by
  rw [screen,← show ((a/8:ℝ):ℂ) = a/8 by push_cast; rfl,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem screen_front (ha : 0 < a) (hd : 0 ≤ d) (hf : z ∈ frontier port) :
    0 ≤ z.re ∧ ((screen a C z).re ≤ a*d-C*z.re ∨
      (z.re = 0 ∧ d ≤ z.im ∧ z.im ≤ 1 ∧ (screen a C z).re ≤ a*z.im)) := by
  rw [screen_re]
  have hh := frontier_inter_subset _ _ hf
  rcases hh with h|h
  · have he : z.re = 0 := (show 0 = z.re from
      frontier_lt_subset_eq continuous_const Complex.continuous_re h.1).symm
    have hn : ‖z‖ ≤ 1 := closure_lt_subset_le continuous_norm continuous_const h.2
    have hb := mul_le_mul_of_nonneg_left (arc_axis he) ha.le
    rw [he]
    refine ⟨le_rfl,?_⟩
    rcases le_total z.im d with hl|hl
    · exact Or.inl (by linarith only [hb,mul_le_mul_of_nonneg_left (max_le hl hd) ha.le])
    rw [max_eq_left (hd.trans hl)] at hb
    exact Or.inr ⟨rfl,hl,(Complex.im_le_norm z).trans hn,by linarith⟩
  have he : 0 ≤ z.re := closure_lt_subset_le continuous_const Complex.continuous_re h.1
  have hn : ‖z‖ = 1 := frontier_lt_subset_eq continuous_norm continuous_const h.2
  refine ⟨he,Or.inl ?_⟩
  exact sub_le_sub (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (arc_border he hn))
    (mul_nonneg ha.le hd)) le_rfl

theorem screen_diff (hd : Differentiable ℂ F) (a C β : ℝ) :
    DiffContOnCl ℂ (fun z => F z * Complex.exp (β*screen a C z)) port := by
  have h₁ := arc_diff.differentiableOn
  have h₂ := arc_diff.continuousOn
  have h₃ := hd.continuous
  unfold screen
  constructor <;> fun_prop

theorem screen_upper (ha : 0 < a) (hd : 0 ≤ d) (hb : 0 < β)
    (hf : Differentiable ℂ F)
    (hu : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ Real.exp (β*(C*z.re + ε)))
    (hs : ∀ z : ℂ, z.re = 0 → d ≤ z.im → z.im ≤ 1 → ‖F z‖ ≤ Real.exp (β*(-a*z.im + ε)))
    (hz : z ∈ port) :
    ‖F z‖ * Real.exp (β*(screen a C z).re) ≤ Real.exp (β*(a*d+ε)) := by
  have he (w : ℂ) : ‖F w*Complex.exp (β*screen a C w)‖ =
      ‖F w‖ * Real.exp (β*(screen a C w).re) := by
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  rw [← he]
  have h₀ : Bornology.IsBounded port :=
    (isBounded_ball (x:=(0:ℂ)) (r:=(1:ℝ))).subset fun u h => mem_ball_zero_iff.mpr h.2
  refine Complex.norm_le_of_forall_mem_frontier_norm_le h₀ (screen_diff hf a C β) ?_
    (subset_closure hz)
  intro w hw
  rw [he]
  obtain ⟨hp,hl|⟨hw₀,hw₁,hw₂,hl⟩⟩ := screen_front (C:=C) ha hd hw
  · apply (mul_le_mul_of_nonneg_right (hu w hp) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  apply (mul_le_mul_of_nonneg_right (hs w hw₀ hw₁ hw₂) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg ha.le hd]) hb.le

end XY.Square.Pin
