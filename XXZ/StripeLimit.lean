module

public import XXZ.StripeEnergy
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The open chain gives the variational lower bound four over pi
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Real Finset

theorem telescope (m : ℕ) :
    (chainEnergy m + 1) * sin (π/(2*(2*(m:ℝ)+1))) = 1 := by
  let δ := π/(2*(2*(m:ℝ)+1))
  let f (k : ℕ) := sin ((2*(k:ℝ)+1)*δ)
  have hs (i : Fin m) : cost i * sin δ = f (i.val+1) - f i.val := by
    have h : angle i = (2*(i.val:ℝ)+2)*δ := by
      unfold angle δ
      field_simp
    unfold f cost
    rw [Nat.cast_add,Nat.cast_one,
      show (2*((i.val:ℝ)+1)+1)*δ = angle i + δ by rw [h]; ring,
      show (2*(i.val:ℝ)+1)*δ = angle i - δ by rw [h]; ring,sin_add,sin_sub]
    ring
  have hm : f m = 1 := by
    rw [show f m = sin ((2*(m:ℝ)+1)*δ) from rfl,
      show (2*(m:ℝ)+1)*δ = π/2 by unfold δ; field_simp,sin_pi_div_two]
  change (chainEnergy m + 1)*sin δ = 1
  rw [add_mul,one_mul,chainEnergy,sum_mul]
  simp_rw [hs]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k),sum_range_sub,hm,
    show f 0 = sin δ by simp [f],sub_add_cancel]

theorem finite_bound (m : ℕ) [NeZero m] : 4 * (m:ℝ) + 2 ≤ (Csquare * m + 1) * π := by
  have he := energy m
  let δ := π/(2*(2*(m:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hp := Csquare_range.1
  have ht : 1 ≤ (Csquare * m + 1) * δ := by
    calc
      _ = (chainEnergy m + 1) * sin δ := (telescope m).symm
      _ ≤ (Csquare * m + 1) * sin δ := by
        have hh : 0 < sin δ := sin_pos_of_pos_of_lt_pi hd
          (by unfold δ; rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pi_pos.le])
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (sin_le hd.le) (by positivity)
  unfold δ at ht
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  linarith

theorem lower : 4 / π ≤ Csquare := by
  rw [div_le_iff₀ pi_pos]
  by_contra! he
  obtain ⟨m,hm⟩ := exists_nat_gt (π / (4 - Csquare * π))
  rw [div_lt_iff₀ (by linarith)] at hm
  have hf := finite_bound (m+1)
  push_cast at hf
  linarith only [hm,hf,he]

theorem pi_bound : 4 / π < 1.273432 := by
  rw [div_lt_iff₀ pi_pos]
  linarith only [pi_gt_d20]

end XY.Square.Stripe
