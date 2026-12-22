module

public import XXZ.FrostFlip

/-!
# Quadratic upper error of the symmetrized hopping weight
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem pair_bound {r a : ℝ} (h : |r| ≤ a) (ha : a ≤ 1) (x y : ℂ) :
    ((Real.exp r:ℂ) * (conj x*y)).re + ((Real.exp (-r):ℂ) * (conj x*y)).re ≤
      (conj x*y).re + (conj x*y).re + a^2*(‖x‖^2 + ‖y‖^2) := by
  have hb : |Real.exp r + Real.exp (-r) - 2| ≤ 2*a^2 := by
    have hn := Real.abs_exp_sub_one_sub_id_le (h.trans ha)
    have hu := Real.abs_exp_sub_one_sub_id_le (show |-r| ≤ 1 by rw [abs_neg]; exact h.trans ha)
    have ha' := pow_le_pow_left₀ (abs_nonneg r) h 2
    rw [sq_abs] at ha'
    rw [abs_le] at hn hu ⊢
    constructor <;> nlinarith
  have hz : |(conj x*y).re| ≤ ‖x‖ * ‖y‖ := by
    simpa [norm_mul] using Complex.abs_re_le_norm (conj x*y)
  have he : (Real.exp r+Real.exp (-r)-2)*(conj x*y).re ≤ 2*a^2*(‖x‖*‖y‖) := (le_abs_self ((Real.exp r+Real.exp (-r)-2)*(conj x*y).re)).trans (by
    rw [abs_mul]
    exact mul_le_mul hb hz (abs_nonneg _) (by positivity))
  simp only [Complex.re_ofReal_mul]
  linarith only [he,mul_nonneg (sq_nonneg a) (sq_nonneg (‖x‖-‖y‖))]

theorem rotate_cap (e : Edge L) (hf : ∀ σ, e ∉ walls σ → |f σ - f (switch e σ)| ≤ a)
    (ha : a ≤ 1) (hv : mass ψ = 1) :
    (ev ψ (conjugate f (Walls.rotate e))).re ≤ (ev ψ (Walls.rotate e)).re + a^2 := by
  have he : (ev ψ (conjugate f (Walls.rotate e))).re +
      (ev ψ (conjugate (-f) (Walls.rotate e))).re ≤
      (ev ψ (Walls.rotate e)).re + (ev ψ (Walls.rotate e)).re +
        a^2*(mass ψ + ∑ σ, ‖ψ (switch e σ)‖^2) := by
    rw [conjugate_ev,conjugate_ev,ev,mass]
    simp only [Complex.re_sum,← sum_add_distrib,Finset.mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [rotate_mv]
    by_cases h : e ∈ walls σ
    · simp only [h,ite_true,mul_zero,Complex.zero_re,add_zero]
      positivity
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,Pi.neg_apply,Pi.neg_apply,
      show -f σ - -f (switch e σ) = -(f σ-f (switch e σ)) by ring]
    exact pair_bound (hf σ h) ha _ _
  rw [← conjugate_adj f (adj_rotate e),ev_adjoint,Complex.conj_re,swap_weight,hv] at he
  linarith

end XY.Square.Frost
