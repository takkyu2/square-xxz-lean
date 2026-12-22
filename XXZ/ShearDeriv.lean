module

public import XXZ.ShearDecrease
public import XXZ.PureLinks

/-!
# First and second derivatives of two ordered exponential factors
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

theorem evaluate (u : Wave X) {M : ℂ → Op X}
    (hm : HasDerivAt M A z) :
    HasDerivAt (fun r => ev u (M r)) (ev u A) z := by
  let l : Op X →ₗ[ℂ] ℂ :=
    { toFun := ev u
      map_add' := ev_add u
      map_smul' := fun c D => ev_smul u c D }
  exact (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt z hm

def two_exp (u : Wave X) (A B : Op X) (x y : ℂ) := ev u (exp (x • A) * exp (y • B))

theorem left_exp (u : Wave X) (A B : Op X) : dx (two_exp u A B) 0 0 = ev u A := by
  simpa only [dx,two_exp,zero_smul,exp_zero,mul_one,one_mul] using
    (evaluate u ((hasDerivAt_exp_smul_const A (0:ℂ)).mul_const (exp ((0:ℂ) • B)))).deriv

theorem right_exp (u : Wave X) (A B : Op X) : dy (two_exp u A B) 0 0 = ev u B := by
  change deriv (fun y : ℂ => ev u (exp ((0:ℂ) • A) * exp (y • B))) 0 = _
  simpa only [zero_smul,exp_zero,mul_one,one_mul] using
    (evaluate u ((hasDerivAt_exp_smul_const B (0:ℂ)).const_mul (exp ((0:ℂ) • A)))).deriv

theorem second_exp (u : Wave X) (A B : Op X) :
    curvature (two_exp u A B) = ev u (A*A + A*B + (A*B+B*B)) := by
  let f := fun z : ℂ => exp (z • A)
  let g := fun z : ℂ => exp (z • B)
  have df (z) : HasDerivAt f (f z * A) z := hasDerivAt_exp_smul_const _ _
  have dg (z) : HasDerivAt g (g z * B) z := hasDerivAt_exp_smul_const _ _
  have he : deriv (fun z => two_exp u A B z z) =
      fun z => ev u ((f z * A) * g z + f z * (g z * B)) :=
    funext fun z => (evaluate u ((df z).fun_mul (dg z))).deriv
  rw [curvature,he]
  have ht := evaluate u ((((df 0).mul_const A).fun_mul (dg 0)).fun_add
    ((df 0).fun_mul ((dg 0).mul_const B)))
  simpa only [f,g,zero_smul,exp_zero,one_mul,mul_one] using ht.deriv

end XY.Square.Shear
