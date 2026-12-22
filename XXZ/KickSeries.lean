module

public import XXZ.KickSurvival
public import XXZ.AdSeries

/-!
# Dimension-free Taylor bounds for the adjoint action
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

theorem geomet {V : ℕ → Op X} (h : HasSum V A) (hv : ∀ n, ‖V n‖ ≤ a^n)
    (ha : 0 ≤ a) (hs : a ≤ 1/2) (m : ℕ) :
    ‖A - ∑ i ∈ range m, V i‖ ≤ 2*a^m := by
  have ht := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right (a^m)
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at ht
  refine ((hasSum_nat_add_iff' m).mpr h).norm_le_of_bounded ht fun n => (hv _).trans ?_
  rw [pow_add]
  gcongr

theorem geometric_ad (h : ‖B‖ ≤ 1) (n : ℕ) :
    ‖((n.factorial:ℝ)⁻¹) • ((Pulse.ad A)^n) B‖ ≤ (2*‖A‖)^n := by
  have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans ?_
  clear hn
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ad_apply,adOp,pow_succ']
    apply (norm_sub_le ..).trans
    exact ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq
      (show ‖A‖*‖((Pulse.ad A)^n) B‖+‖((Pulse.ad A)^n) B‖*‖A‖ =
        2*‖A‖*‖((Pulse.ad A)^n) B‖ by ring)).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

theorem second (ha : 2*‖A‖ ≤ 1/2) (hb : ‖B‖ ≤ 1) :
    ‖exp A * B * exp (-A) - (B + adOp A B + (1/2:ℝ) • adOp A (adOp A B))‖ ≤
      2*(2*‖A‖)^3 := by
  have h := geomet (by_ad_sum A B) (geometric_ad hb) (by positivity) ha 3
  norm_num [sum_range_succ,Nat.factorial,pow_two,mul_apply_eq_comp,ad_apply] at h ⊢
  exact h

theorem first (ha : ‖A‖ ≤ 1/2) : ‖exp A - (1+A)‖ ≤ 2*‖A‖^2 := by
  have h := geomet (exp_series_hasSum_exp' (𝕂 := ℝ) A) (fun n => ?_) (norm_nonneg _) ha 2
  · simpa [sum_range_succ] using h
  have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans (norm_pow_le ..)

end XY.Square.Kick
