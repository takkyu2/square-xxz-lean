module

public import XXZ.CurvatureLinear

/-!
# Integrating the first-order response of a supporting functional
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}

theorem supported (h : ∀ x y : ℝ, (y-x)*v x ≤ u y - u x)
    (hc : ContinuousAt v a) : HasDerivAt u (v a) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={a}ᶜ))
  have hl := ht.min (tendsto_const_nhds (x:=v a))
  have hu := ht.max (tendsto_const_nhds (x:=v a))
  rw [min_self] at hl
  rw [max_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show x ≠ a from hx) with he|he
    · apply (min_le_left ..).trans
      rw [le_div_iff_of_neg (sub_neg.mpr he)]
      linarith only [h x a]
    apply (min_le_right ..).trans
    rw [le_div_iff₀ (sub_pos.mpr he)]
    linarith only [h a x]
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show x ≠ a from hx) with he|he
  · apply le_trans _ (le_max_right ..)
    rw [div_le_iff_of_neg (sub_neg.mpr he)]
    linarith only [h a x]
  apply le_trans _ (le_max_left ..)
  rw [div_le_iff₀ (sub_pos.mpr he)]
  linarith only [h x a]

theorem integrate (h : ∀ x, HasDerivAt u (v x) x)
    (ht : Tendsto (fun x => v x/x) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun x => 2*(u x - u 0)/x^2) (𝓝[≠] 0) (𝓝 a) := by
  have h₁ (x : ℝ) : HasDerivAt (fun x => 2*(u x - u 0)) (2*v x) x :=
    ((h x).sub_const _).const_mul _
  have h₂ (x : ℝ) : HasDerivAt (fun x => x^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  apply HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall h₁) (Eventually.of_forall h₂)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) hx
  · simpa using (h₁ 0).continuousAt.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
  · simpa using (h₂ 0).continuousAt.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
  exact ht.congr fun x => (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm

end XY.Square.Curvature
