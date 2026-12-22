module

public import XXZ.ShearTail
public import XXZ.Ward

/-!
# A finite-volume Laplace estimate with no separation assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X}
  {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem stable (hu : Upper.Law u) (hv : Plain u) : StableTable (pureMoments u) := by
  have hs := channel_spec id hu hv (Upper.Flow.one _)
  have he : channel id u 1 = fun w v => pureMoments u (w++v) := by
    funext w v
    simp [channel,pureMoments,wordOp_append]
  rw [he] at hs
  exact ⟨hs.unit,fun w => hs.real [] w,hs.control⟩

theorem laplace (hu : Upper.Law u) (hv : Plain u) (hp : ∀ σ, 0 ≤ (u σ).re)
    (T : Finset X) (hs : 0 < s) :
    ∑ σ, ‖u σ‖^2 * Real.exp (-4*s*∑ i ∈ T, ratio u σ i) ≤
      Real.exp (4*s^2*(T.card + ∑ i ∈ T, ∑ j ∈ T, corrY u 1 i j) -
        2*s*∑ i ∈ T, (ev u (ladder i false)).re) := by
  let b : ℝ := T.card + ∑ i ∈ T, ∑ j ∈ T, corrY u 1 i j
  have hb : 0 ≤ b := add_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    corrY_nonneg hu hv (Upper.Flow.one _) i j)
  have ha := norm_upper (stable hu hv) hv (cost hv hu.unit T) hb hs
    (a := 2*(ev u (lowering T)).re - 4*s*b) (sub_add_cancel _ _).le
    (left_exp ..) (right_exp ..)
  rw [order] at ha
  apply le_trans (b := mass (run T u (β*s)))
  · refine sum_le_sum fun σ _ => ?_
    apply (mul_le_mul_of_nonneg_right (restore hu hv hp T σ hs.le) (Real.exp_pos _).le).trans
    rw [mul_right_comm,← Real.exp_add,neg_mul,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]
  apply ha.trans
  unfold b
  exact le_of_eq (congrArg Real.exp (by ring))

theorem by_norm (u : Wave X) (σ : Config X) (i : X) :
    ratio (modulus u) σ i = ‖(ladder i false *ᵥ u) σ‖ / ‖u σ‖ := by
  rw [ratio,ladder_apply,ladder_apply]
  by_cases h : σ i = false
  · simp only [h,↓reduceIte,modulus,← Complex.ofReal_div,Complex.ofReal_re]
  simp [h]

theorem moment (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : InField t K μ h E L ψ) (T : Finset (Site L)) (hs : 0 < s) :
    ∑ σ, ‖ψ σ‖^2 * Real.exp (-4*s*∑ i ∈ T, ‖(ladder i false *ᵥ ψ) σ‖/‖ψ σ‖) ≤
      Real.exp (4*s^2*(T.card + ∑ i ∈ T, ∑ j ∈ T, (ev ψ (W i * W j)).re) -
        2*s*∑ i ∈ T, (ev ψ (ladder i false)).re) := by
  have hφ := in_field.mp hg
  have hv := hφ.modulus ht.le hh.le
  have hp := source_law ht.le hk hh hv
  have hr := plain_modulus ψ
  have hu (i j : Site L) : corrY (modulus ψ) 1 i j = (ev ψ (W i * W j)).re := by
    have he := W_corr hr fixed_one i j
    rw [mul_one,same_source ht.le hk hh hv hφ] at he
    rw [he,Complex.ofReal_re]
  have hl (σ : Config (Site L)) : ‖modulus ψ σ‖ = ‖ψ σ‖ := by simp [modulus]
  simpa only [hl,hu,by_norm,same_source ht.le hk hh hv hφ] using
    laplace hp hr (by simp [modulus]) T hs

end XY.Square.Shear
