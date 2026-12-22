module

public import XXZ.CurvatureUniform

/-!
# Directional derivatives are stable under real displacements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Curvature

open Metric Response Sources

variable {f g F G : ℂ → ℂ} {a b c d M x y r s t : ℝ} {z w : ℂ}
  {u v : ℝ → ℝ}
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : E → ℝ} {X Y Z : E}

theorem Uniform.cont (h : Uniform A) (X Z : E) :
    Tendsto (fun t : ℝ => A (X + t • Z)) (𝓝 0) (𝓝 (A X)) := by
  simpa only [zero_smul,add_zero] using (h.diff X Z).continuousAt.tendsto

theorem Uniform.partial_limit (h : Uniform A) (X Y Z : E) :
    Tendsto (fun t : ℝ => partialAt A (X + t • Z) Y) (𝓝 0) (𝓝 (partialAt A X Y)) := by
  obtain ⟨r,C,hr,hh⟩ := h.error Y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : Tendsto (fun x : ℝ => C*|x|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun x : ℝ => C*|x|) 0 by fun_prop).continuousWithinAt
      (s:=Set.Ioi 0) |>.tendsto
  obtain ⟨x,hx,hx',hc⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, x < r from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)).and
      (hu.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))))).exists
  have hx : 0 < x := hx
  have hy (X : E) := hh X x hx.ne' (by rwa [abs_of_pos hx])
  have ht := ((h.cont (X+x • Y) Z).sub (h.cont X Z)).div_const x
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with t h₁
  rw [Real.dist_eq] at h₁ ⊢
  rw [add_right_comm X (x • Y) (t • Z)] at h₁
  have hc : C*|x| < ε/3 := hc
  apply abs_lt.mpr
  constructor <;> linarith only [abs_le.mp (hy X),abs_le.mp (hy (X+t • Z)),abs_lt.mp h₁,hc]

theorem Uniform.shifted (h : Uniform A) (X Y Z : E) :
    Tendsto (fun t : ℝ => (A (X + t • Z + t • Y) - A (X + t • Z))/t)
      (𝓝[≠] 0) (𝓝 (partialAt A X Y)) := by
  obtain ⟨r,C,hr,hh⟩ := h.error Y
  have hu : Tendsto (fun t : ℝ => C*|t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun x : ℝ => C*|x|) 0 by fun_prop).continuousWithinAt
      (s:={(0:ℝ)}ᶜ) |>.tendsto
  have ht := (h.partial_limit X Y Z).mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have hd : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      |(A (X + t • Z + t • Y) - A (X + t • Z))/t - partialAt A (X+t • Z) Y| ≤ C*|t| := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)] with t ht hh'
    exact hh _ t ht (abs_lt.mpr hh')
  have he := ht.sub hu
  have hf := ht.add hu
  rw [sub_zero] at he
  rw [add_zero] at hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he hf
    (hd.mono fun t hh => by linarith [(abs_le.mp hh).1])
    (hd.mono fun t hh => by linarith [(abs_le.mp hh).2])

end XY.Square.Curvature
