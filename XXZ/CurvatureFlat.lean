module

public import XXZ.CurvatureAxes

/-!
# The radial defect is of smaller order than the square of the tilt
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}

theorem cast_tend : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto

theorem flatness (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (f x).re ≤ (f 0).re)
    (hi : ∀ᶠ x : ℝ in 𝓝 0, (f (imaginary x)).re ≤ (f 0).re) :
    Tendsto (fun x : ℝ => ((f x).re - (f 0).re)/x^2) (𝓝[≠] 0) (𝓝 0) := by
  have hu : ∀ᶠ x : ℝ in 𝓝 0, (f (x*(1:ℂ))).re ≤ (f 0).re := by simpa
  have hd : deriv f 0 = 0 := by
    apply Complex.ext
    · simpa using max_dir hf 1 hu
    simpa using max_dir hf Complex.I hi
  have hs : (second f 0).re = 0 := by
    apply le_antisymm
    · simpa using second_dir hf hd 1 hu
    simpa using second_dir hf hd Complex.I hi
  have he : Tendsto (fun x : ℝ => (second f x).re) (𝓝 0) (𝓝 0) := by
    conv_rhs => arg 1; rw [← hs]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (((hf.dslope 0).dslope 0).continuousAt.tendsto.comp cast_tend)
  refine (he.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh := congrArg Complex.re (quadratic hd (x:ℂ))
  rw [Complex.sub_re,← Complex.ofReal_pow,Complex.re_ofReal_mul] at hh
  rw [hh,mul_div_cancel_left₀ _ (pow_ne_zero _ (show x ≠ 0 from hx))]

theorem near_small : ∀ᶠ x : ℝ in 𝓝 0, (x:ℂ) ∈ small :=
  cast_tend.eventually (small_open.mem_nhds small_zero)

end XY.Square.Curvature
