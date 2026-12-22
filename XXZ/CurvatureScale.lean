module

public import XXZ.CurvatureRadial

/-!
# The radial identity is invariant under real dilations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}

theorem away_scale (hr : r ≠ 0) : Tendsto (fun t => t*r) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using
    (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).mul_const r,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_ne_zero (show t ≠ 0 from ht) hr

theorem Radial.scale (h : Radial u v) (hr : r ≠ 0) :
    Radial (fun t => u (t*r)) (fun t => v (t*r)) := by
  have hc : ContinuousAt (fun t : ℝ => t*r) 0 := by fun_prop
  have hd : DifferentiableAt ℝ (fun t : ℝ => t*r) 0 := by fun_prop
  refine ⟨by simpa using h.a,by simpa using h.b,?_,?_,?_⟩
  · exact ContinuousAt.comp (by simpa using h.cont : ContinuousAt u (0*r)) hc
  · exact DifferentiableAt.comp _ (by simpa using h.diff : DifferentiableAt ℝ v (0*r)) hd
  have ht := (h.flat.comp (away_scale hr)).mul_const (r^2)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [Function.comp_apply]
  field_simp

end XY.Square.Curvature
