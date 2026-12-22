module

public import XXZ.CurvatureScale

/-!
# Uniform remainder for a secant at the origin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}

theorem smooth_lip (hf : Smooth a f) (hz : z ∈ small) :
    ‖f z - f 0‖ ≤ (4*a)*‖z‖ := by
  have hm : Set.MapsTo f small (closedBall (f 0) (a+a)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le ..).trans (add_le_add (hf.bound _ hw) (hf.bound _ Response.small_zero))
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.diff hm hz
  rw [dist_zero_right,dist_eq_norm_sub,show (a+a)/(1/2)=4*a by ring] at he
  exact he

theorem smooth_dslope (hf : Smooth a f) : Smooth (4*a) (dslope f 0) := by
  have hh := hf.diff.analyticOnNhd small_open
  have hd : DifferentiableOn ℂ (dslope f 0) small :=
    fun z hz => ((hh z hz).dslope 0).differentiableAt.differentiableWithinAt
  have hu (z) (hz : z ∈ small) (hn : z ≠ 0) : ‖dslope f 0 z‖ ≤ 4*a := by
    rw [dslope_of_ne _ hn,slope_def_field,sub_zero,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact smooth_lip hf hz
  refine ⟨hd,fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl|hn
  · refine le_of_tendsto ((((hh 0 hz).dslope 0).continuousAt.tendsto.norm).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (small_open.mem_nhds hz),self_mem_nhdsWithin]
      with z hz hn
    exact hu _ hz hn
  exact hu _ hz hn

theorem secant (hf : Smooth a f) (hx : |x| < 1/2) (hn : x ≠ 0) :
    |((f x).re - (f 0).re)/x - (deriv f 0).re| ≤ 4*(4*a)*|x| := by
  have hh := smooth_lip (smooth_dslope hf) (real_in x hx)
  rw [dslope_same,dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hn),slope_def_field,sub_zero,
    Complex.norm_real,Real.norm_eq_abs] at hh
  have he := (Complex.abs_re_le_norm _).trans hh
  rwa [Complex.sub_re,Complex.div_ofReal_re,Complex.sub_re] at he

end XY.Square.Curvature
