module

public import XXZ.Envelope

/-!
# A logarithmic barrier continuous on the closed right half disk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

def port := {z : ℂ | 0 < z.re} ∩ {z : ℂ | ‖z‖ < 1}

def arc (z : ℂ) := -(z * Complex.log z) - 4 * Complex.I * z + 8 * (z^2-2*z)

theorem arc_re (z : ℂ) : (arc z).re =
    -z.re * Real.log ‖z‖ + (z.arg+4)*z.im + 8*(z.re^2-z.im^2-2*z.re) := by
  simp [arc,Complex.mul_re,Complex.mul_im,Complex.log_re,Complex.log_im,sq]
  ring

theorem arc_real (hx : 0 < x) :
    (arc x).re = -x * Real.log x + 8*(x^2-2*x) := by
  rw [arc_re,Complex.norm_real,Real.norm_of_nonneg hx.le]; simp

theorem continuous_mul_log (hz : 0 ≤ z.re) :
    ContinuousAt (fun w : ℂ => w * Complex.log w) z := by
  by_cases hn : z = 0
  · subst z
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    simp only [zero_mul,sub_zero,norm_mul]
    have hc : ContinuousAt (fun w : ℂ => |‖w‖*Real.log ‖w‖| + ‖w‖*Real.pi) 0 :=
      ((Real.continuous_mul_log.comp continuous_norm).abs.add
        (continuous_norm.mul continuous_const)).continuousAt
    apply squeeze_zero (fun w => by positivity) _ (by simpa [ContinuousAt] using hc)
    intro w
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Complex.log_re,Complex.log_im] using (Complex.norm_le_abs_re_add_abs_im
      (Complex.log w)).trans (add_le_add_right (show |(Complex.log w).im| ≤ Real.pi from
        by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _) _)
  apply continuousAt_id.mul (continuousAt_id.clog ?_)
  simp only [id_eq,Complex.mem_slitPlane_iff]
  exact hz.eq_or_lt.elim (fun h => Or.inr fun he => hn (Complex.ext h.symm he)) Or.inl

theorem arc_diff : DiffContOnCl ℂ arc port := by
  constructor
  · have hd := (differentiableOn_id (s:=port) (𝕜:=ℂ)).clog
      (fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inl hz.1))
    simp only [id_eq] at hd
    unfold arc
    fun_prop
  intro z hz
  have ha : 0 ≤ z.re := closure_lt_subset_le continuous_const Complex.continuous_re
    (closure_mono Set.inter_subset_left hz)
  have hb := continuous_mul_log ha
  apply ContinuousAt.continuousWithinAt
  unfold arc
  fun_prop

theorem arc_border (hz : 0 ≤ z.re) (hn : ‖z‖ = 1) : (arc z).re ≤ 0 := by
  have h₁ := (Complex.abs_im_le_norm z).trans_eq hn
  have h₂ : |z.arg + 4| ≤ 8 := by
    have := abs_le.mp (Complex.abs_arg_le_pi z)
    rw [abs_le]; constructor <;> linarith [Real.pi_lt_four]
  have h₃ : (z.arg+4)*z.im ≤ 8 := (le_abs_self _).trans (by
    rw [abs_mul]; exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have he := Complex.sq_norm z
  rw [hn,Complex.normSq_apply] at he
  rw [arc_re,hn,Real.log_one]
  nlinarith [le_trans (Complex.re_le_norm z) hn.le]

theorem arc_axis (hz : z.re = 0) : (arc z).re ≤ 8*max z.im 0 := by
  rw [arc_re,hz]
  have ha := abs_le.mp (Complex.abs_arg_le_pi z)
  rcases le_total 0 z.im with hp|hp
  · rw [max_eq_left hp]
    nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_right
      (show z.arg ≤ 4 by linarith [Real.pi_lt_four]) hp]
  rw [max_eq_right hp]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ z.arg+4 by linarith [Real.pi_lt_four]) hp]

end XY.Square.Pin
