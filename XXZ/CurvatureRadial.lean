module

public import XXZ.CurvatureFlat

/-!
# Second-order tangent to the unit circle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}

structure Radial (u v : ℝ → ℝ) : Prop where
  a : u 0 = 1
  b : v 0 = 0
  cont : ContinuousAt u 0
  diff : DifferentiableAt ℝ v 0
  flat : Tendsto (fun x => (u x ^ 2 + v x ^ 2 - 1)/x^2) (𝓝[≠] 0) (𝓝 0)

theorem Radial.first (h : Radial u v) :
    Tendsto (fun x => v x/x) (𝓝[≠] 0) (𝓝 (deriv v 0)) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp h.diff.hasDerivAt
  exact ht.congr fun x => by rw [slope_def_field,h.b,sub_zero,sub_zero]

theorem Radial.second (h : Radial u v) :
    Tendsto (fun x => 2*(u x - 1)/x^2) (𝓝[≠] 0) (𝓝 (-(deriv v 0)^2)) := by
  have hc := (h.cont.tendsto.add_const 1).mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [h.a] at hc
  have ht := ((h.flat.sub (h.first.pow 2)).const_mul 2).div hc (by norm_num)
  rw [zero_sub,one_add_one_eq_two,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [hc.eventually (eventually_ne_nhds (by norm_num : (1:ℝ)+1 ≠ 0)),
    self_mem_nhdsWithin] with x hx hh
  have hx' : u x + 1 ≠ 0 := hx
  have hn : x ≠ 0 := hh
  dsimp
  field_simp
  ring

theorem radial_of_product (hf : AnalyticAt ℂ f 0) (h₀ : (f 0).re = 1)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (f x).re = u x ^ 2 + v x ^ 2)
    (h : ∀ x, u x ^ 2 + v x ^ 2 ≤ 1)
    (hi : ∀ᶠ x : ℝ in 𝓝 0, (f (imaginary x)).re ≤ 1)
    (ha : u 0 = 1) (hb : v 0 = 0) (hu : ContinuousAt u 0) (hv : DifferentiableAt ℝ v 0) :
    Radial u v := by
  refine ⟨ha,hb,hu,hv,?_⟩
  rw [← h₀] at hi
  have hl := flatness hf (hr.mono fun x hx => hx.trans_le ((h _).trans_eq h₀.symm)) hi
  exact hl.congr' ((hr.filter_mono nhdsWithin_le_nhds).mono fun x hx => by rw [h₀,hx])

end XY.Square.Curvature
