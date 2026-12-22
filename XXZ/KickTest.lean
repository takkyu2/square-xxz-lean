module

public import XXZ.RibbonTop
public import XXZ.FiniteTest

/-!
# Stable transfer matrices and positive powers in the full occupation space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}

theorem trace_psd (ha : A.PosSemidef) : ‖A‖ ≤ ‖A.trace‖ := by
  have hh := ha.isHermitian
  rw [← resolve_eq hh, norm_resolve, trace_resolve_one]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simp only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ha.eigenvalues_nonneg _)]
  exact (single_le_sum (fun j _ => ha.eigenvalues_nonneg j) (mem_univ i)).trans (le_abs_self _)

theorem detector (X : Type) [Fintype X] :
    ∃ φ : Op X →L[ℂ] ℂ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ A, Good A → φ A ≠ 0) ∧ (∀ A, ‖φ A‖ ≤ Real.exp C * ‖A‖) ∧
      ∀ A, A.PosSemidef → ‖A‖ ≤ Real.exp C * ‖φ A‖ := by
  have ht := ((test_cont X).continuousAt (x:=1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Iio 1))
  obtain ⟨r,hr,hl,hu⟩ := ((ht.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))).and
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one) : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r)
      self_mem_nhdsWithin)).exists
  rw [dist_eq_norm_sub] at hr
  let C := ‖test X r‖ + 2
  have he : C + 1 ≤ Real.exp C := Real.add_one_le_exp _
  refine ⟨test X r,C,by unfold C; positivity,fun _ h => test_ne hl hu h,fun A =>
    ((test X r).le_opNorm A).trans (mul_le_mul_of_nonneg_right (by unfold C at he; linarith)
      (norm_nonneg _)),?_⟩
  intro A ha
  have h₁ := ((test X r - test X 1).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))
  rw [_root_.sub_apply,test_one] at h₁
  have h₂ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h₁)
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp C by
    unfold C at he; linarith [norm_nonneg (test X r)]) (norm_nonneg _))
  linarith only [h₂.1,trace_psd ha]

theorem norm_two_power (ha : A.IsHermitian) (n : ℕ) : ‖A^(2^n:ℕ)‖ = ‖A‖^(2^n:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, sq, sq, ← ih]
    have h := @CStarRing.norm_star_mul_self (Op X) _ _ _ (A^(2^n:ℕ))
    rwa [(ha.pow _).isSelfAdjoint] at h

end XY.Square.Kick
