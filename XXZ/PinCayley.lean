module

public import XXZ.Envelope

/-!
# Disk coordinates for comparison at two positive scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

def relative (z w : ℂ) := (z-w)/(z+conj w)
def openUp (x : ℝ) (u : ℂ) := x*(1+u)/(1-u)

theorem boost (z w : ℂ) :
    ‖z+conj w‖^2 = ‖z-w‖^2 + 4*z.re*w.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

theorem plus_ne (hz : z ∈ right) (hw : w ∈ right) : z + conj w ≠ 0 := by
  intro e
  have h : 0 < (z+conj w).re := by rw [Complex.add_re,Complex.conj_re]; exact add_pos hz hw
  simp [e] at h

theorem relative_mem (hz : z ∈ right) (hw : w ∈ right) : relative z w ∈ ball 0 1 := by
  rw [mem_ball_zero_iff,relative,norm_div,div_lt_one (norm_pos_iff.mpr (plus_ne hz hw))]
  have hp := mul_pos (show 0 < z.re from hz) (show 0 < w.re from hw)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  linarith only [boost z w,hp]

theorem away (hz : z ∈ ball (0:ℂ) 1) : 1-z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h,mem_ball_zero_iff,norm_one] at hz
  exact lt_irrefl _ hz

theorem opens (hx : 0 < x) (hz : z ∈ ball (0:ℂ) 1) : openUp x z ∈ right := by
  have he : 0 < 1 - Complex.normSq z := by
    rw [← Complex.sq_norm]
    nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]
  change 0 < (openUp x z).re
  rw [openUp,Complex.div_re]
  have hp := Complex.normSq_pos.mpr (away hz)
  rw [← add_div]
  apply div_pos _ hp
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.add_re,Complex.one_re,
    Complex.add_im,Complex.one_im,Complex.sub_re,Complex.sub_im]
  rw [Complex.normSq_apply] at he
  linarith only [mul_pos hx he]

theorem unroll (hx : 0 < x) (hz : z ∈ right) : openUp x (relative z x) = z := by
  have h := away (relative_mem hz (real_mem hx))
  have hp := plus_ne hz (real_mem hx)
  unfold openUp relative at *
  rw [Complex.conj_ofReal] at hp h ⊢
  rw [div_eq_iff h]
  field_simp
  ring

end XY.Square.Pin
