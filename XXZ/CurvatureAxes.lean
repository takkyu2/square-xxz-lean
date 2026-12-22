module

public import XXZ.SourcesRadius

/-!
# Second-order flatness from two perpendicular axes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}

theorem max_dir (hf : AnalyticAt ℂ f 0) (z : ℂ)
    (h : ∀ᶠ x : ℝ in 𝓝 0, (f (x*z)).re ≤ (f 0).re) :
    (z * deriv f 0).re = 0 := by
  have hc : HasDerivAt (fun u : ℂ => f (u*z)) (z * deriv f 0) ((0:ℝ):ℂ) := by
    have hi : HasDerivAt f (deriv f 0) (((0:ℝ):ℂ)*z) := by
      simpa using hf.differentiableAt.hasDerivAt
    simpa [mul_comm,Function.comp_def] using hi.comp ((0:ℝ):ℂ) ((hasDerivAt_id' _).mul_const z)
  have hm : IsLocalMax (fun x : ℝ => (f (x*z)).re) 0 := by
    change ∀ᶠ x : ℝ in 𝓝 0, _ ≤ (f (((0:ℝ):ℂ)*z)).re
    simpa
  exact hm.hasDerivAt_eq_zero hc.real_of_complex

def second (f : ℂ → ℂ) := dslope (dslope f 0) 0

theorem quadratic (hd : deriv f 0 = 0) (z : ℂ) :
    f z - f 0 = z^2 * second f z := by
  have h₁ := sub_smul_dslope f 0 z
  have h₂ := sub_smul_dslope (dslope f 0) 0 z
  simp only [sub_zero,smul_eq_mul,dslope_same,hd] at h₁ h₂
  rw [← h₁,← h₂,sq,mul_assoc,second]

theorem real_in (x : ℝ) (hx : |x| < 1/2) : (x:ℂ) ∈ small := by simpa [small] using hx

theorem trend (z : ℂ) : Tendsto (fun x : ℝ => (x:ℂ)*z) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).continuousWithinAt
    (s:=Set.Ioi 0) |>.tendsto.mul_const z

theorem second_dir (hf : AnalyticAt ℂ f 0) (hd : deriv f 0 = 0) (z : ℂ)
    (h : ∀ᶠ x : ℝ in 𝓝 0, (f (x*z)).re ≤ (f 0).re) :
    (z^2 * second f 0).re ≤ 0 := by
  have hc := ((hf.dslope 0).dslope 0).continuousAt.tendsto.comp (trend z)
  refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (hc.const_mul (z^2))) ?_
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with x hx hi
  have hh := congrArg Complex.re (quadratic hd ((x:ℂ)*z))
  rw [Complex.sub_re,mul_pow,mul_assoc,← Complex.ofReal_pow,Complex.re_ofReal_mul] at hh
  exact nonpos_of_mul_nonpos_right (hh.symm.trans_le (sub_nonpos.mpr hi)) (pow_pos (show 0 < x from hx) _)

end XY.Square.Curvature
