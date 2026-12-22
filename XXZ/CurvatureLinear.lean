module

public import XXZ.CurvatureShift

/-!
# Linearity of the leading weak-field susceptibility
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

theorem Uniform.delta (h : Uniform A) (X Y : E) :
    Tendsto (fun t : ℝ => (A (X + t • Y) - A X)/t) (𝓝[≠] 0) (𝓝 (partialAt A X Y)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp (h.diff X Y)).congr ?_
  intro t
  rw [slope_def_field,zero_smul,add_zero,sub_zero]

theorem Uniform.plus (h : Uniform A) (X Y Z : E) :
    partialAt A X (Y+Z) = partialAt A X Y + partialAt A X Z := by
  apply tendsto_nhds_unique (h.delta X (Y+Z))
  refine ((h.delta X Y).add (h.shifted X Z Y)).congr ?_
  intro t
  rw [smul_add,← add_assoc,← add_div]
  ring

theorem Uniform.scale (h : Uniform A) (X Y : E) (a : ℝ) :
    partialAt A X (a • Y) = a * partialAt A X Y := by
  have hh : HasDerivAt (fun t : ℝ => A (X + t • Y)) (partialAt A X Y) (0*a) := by
    rw [zero_mul]; exact h.diff X Y
  have hu := hh.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a)
  apply (h.diff X (a • Y)).unique
  simpa only [Function.comp_def,one_mul,smul_smul,mul_comm (partialAt A X Y)] using hu

def Uniform.linear (h : Uniform A) (X : E) : E →ₗ[ℝ] ℝ where
  toFun := partialAt A X
  map_add' := h.plus X
  map_smul' a Y := h.scale X Y a

theorem Uniform.origin (h : Uniform A) (Y : E) :
    h.linear 0 Y = deriv (fun x : ℝ => A (x • Y)) 0 := by
  change deriv (fun x : ℝ => A (0 + x • Y)) 0 = _
  simp only [zero_add]

end XY.Square.Curvature
