module

public import XXZ.KickIdle

/-!
# Survival probabilities, difference norms and the energy of a cooled vector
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

theorem mass_sq (v : Wave X) (ha : A.IsHermitian) :
    mass (A *ᵥ v) = Pulse.val v (A*A) := by
  simpa only [ha.eq] using (val_square v A).symm

theorem mass_short (v : Wave X) (ha : ‖A‖ ≤ 1) : mass (A *ᵥ v) ≤ mass v := by
  simpa using (mass_bound v A).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (mass_nonneg v))

theorem survives (p : Parameters) (v : Wave (Site L)) (s : ℝ) :
    mass (cold p L s *ᵥ v) = Pulse.val v (cold p L (s+s)) := by
  rw [mass_sq _ (cold_h ..),cold_add]

theorem cold_lower (p : Parameters) (v : Wave (Site L)) (s : ℝ) :
    mass v - s*Faint.cost p v ≤ Pulse.val v (cold p L s) := by
  have h := free_h p L
  have hu := resolve_ev h (fun _ => 1) v
  simp only [Complex.ofReal_one,resolve_one,ev_one,Complex.ofReal_re] at hu
  have he := resolve_ev h h.eigenvalues v
  rw [resolve_eq] at he
  rw [Pulse.val,cold,resolve_exp h,resolve_ev,Faint.cost,he,hu,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm,← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-s*h.eigenvalues i)])
    (sq_nonneg _)

theorem cold_higher (p : Parameters) (v : Wave (Site L)) (hs : 0 ≤ s) :
    mass (cold p L s *ᵥ v) ≤ Pulse.val v (cold p L s) := by
  rw [survives,Pulse.val,Pulse.val,cold,cold,resolve_exp (free_h p L),resolve_ev,
    resolve_exp (free_h p L),resolve_ev]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith) (low_nn ..)

theorem cold_loss (p : Parameters) (v : Wave (Site L)) (hs : 0 ≤ s) :
    mass (cold p L s *ᵥ v - v) ≤ mass v - mass (cold p L s *ᵥ v) := by
  let u := cold p L s *ᵥ v
  have h := congrArg Complex.re (br_self (u-v))
  rw [sub_br,br_sub,br_sub,br_self,br_self,br_flip u v] at h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at h
  have hh := cold_higher p v hs
  change mass u ≤ (ev v _).re at hh
  rw [← br_ev] at hh
  change mass (u-v) ≤ mass v - mass u
  linarith only [h,hh]

theorem cold_energy (p : Parameters) (v : Wave (Site L)) (hs : 0 < s) :
    Faint.cost p (cold p L s *ᵥ v) ≤ 1/s * mass v := by
  rw [Faint.cost,ev_post,(cold_h ..).eq,mul_assoc]
  exact (val_norm v _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
    (by simpa using mul_le_mul (cold_norm p L hs.le) (free_norm p L hs) (norm_nonneg _) zero_le_one)) (mass_nonneg v))

end XY.Square.Kick
