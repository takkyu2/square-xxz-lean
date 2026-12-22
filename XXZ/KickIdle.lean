module

public import XXZ.KickCold

/-!
# A longer imaginary time absorbs a shorter one uniformly in the volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}

theorem exp_x (_hs : 0 ≤ s) : s * Real.exp (-s) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  linarith only [Real.add_one_le_exp s]

theorem exp_loss (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 < u) :
    |Real.exp (-u*s) * Real.exp (-t*s) - Real.exp (-u*s)| ≤ t/u := by
  rw [neg_mul,neg_mul,← mul_sub_one,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
  have h := mul_le_mul_of_nonneg_left
    (show -(Real.exp (-(t*s))-1) ≤ t*s by linarith only [Real.add_one_le_exp (-(t*s))])
    (Real.exp_pos (-(u*s))).le
  apply h.trans
  rw [le_div_iff₀ hu]
  nlinarith only [mul_le_mul_of_nonneg_left (exp_x (mul_nonneg hu.le hs)) ht]

theorem cold_idle (p : Parameters) (L : ℕ) (ht : 0 ≤ t) (hu : 0 < u) :
    ‖cold p L u * cold p L t - cold p L u‖ ≤ t/u := by
  rw [cold,cold,resolve_exp (free_h p L),resolve_exp (free_h p L),resolve_mul,resolve_sub,
    norm_resolve,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact exp_loss (low_nn p L _) ht hu

theorem idle_cold (p : Parameters) (L : ℕ) (ht : 0 ≤ t) (hu : 0 < u) :
    ‖cold p L t * cold p L u - cold p L u‖ ≤ t/u := by
  rw [cold_add,add_comm t u,← cold_add]
  exact cold_idle p L ht hu

theorem free_norm (p : Parameters) (L : ℕ) (ht : 0 < t) :
    ‖free p L * cold p L t‖ ≤ 1/t := by
  rw [cold,resolve_exp (free_h p L)]
  conv_lhs => arg 1; lhs; rw [← resolve_eq (free_h p L)]
  rw [resolve_mul,norm_resolve,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (low_nn ..) (Real.exp_pos _).le),le_div_iff₀' ht,← mul_assoc,
    neg_mul]
  exact exp_x (mul_nonneg ht.le (low_nn ..))

end XY.Square.Kick
