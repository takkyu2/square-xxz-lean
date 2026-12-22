module

public import XXZ.Rayleigh

/-!
# Two simultaneous upper-half-plane perturbations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}

/-- A rational path with unit derivative at the real origin. -/
def turn (a : ℝ) (z : ℂ) := z / (1 + (a:ℂ)*z)

theorem turn_denom (a : ℝ) (hz : 0 < z.im) : 1 + (a:ℂ)*z ≠ 0 := by
  by_cases ha : a = 0
  · simp [ha]
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.one_im,Complex.im_ofReal_mul,zero_add,Complex.zero_im] at hi
  exact (mul_ne_zero ha hz.ne') hi

theorem turn_up (a : ℝ) (hz : 0 < z.im) : 0 < (turn a z).im := by
  simp only [turn,Complex.div_im,Complex.add_re,Complex.one_re,Complex.add_im,
    Complex.one_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,zero_add,← sub_div]
  rw [show z.im * (1+a*z.re)-z.re*(a*z.im) = z.im by ring]
  exact div_pos hz (Complex.normSq_pos.mpr (turn_denom a hz))

@[simp] theorem turn_zero (a : ℝ) : turn a 0 = 0 := by simp [turn]

theorem turn_diff (a : ℝ) (hz : 0 < z.im) : DifferentiableAt ℂ (turn a) z :=
  differentiableAt_id.div (by fun_prop) (turn_denom a hz)

theorem turn_start (a : ℝ) : HasDerivAt (turn a) 1 0 := by
  unfold turn
  simpa using ((hasDerivAt_id' (0:ℂ)).fun_div
    (((hasDerivAt_id' (0:ℂ)).const_mul (a:ℂ)).const_add 1) (by simp))

theorem chain (hl : ∀ y, Deg k (fun x => F x y)) (hr : ∀ x, Deg n (F x))
    {f g : ℂ → ℂ} {u v : ℂ} (hf : HasDerivAt f u z) (hg : HasDerivAt g v z) :
    HasDerivAt (fun t => F (f t) (g t)) (dx F (f z) (g z)*u + dy F (f z) (g z)*v) z := by
  let S := range (k+1)
  let B := fun i => piece k 0 i
  let A := fun i => node 0 i
  have he (x y : ℂ) : F x y = ∑ i ∈ S, F (A i) y * (B i).eval x :=
    (hl y).interpolate_fn _
  have hd : dx F (f z) (g z) = ∑ i ∈ S, F (A i) (g z) *
      (Polynomial.derivative (B i)).eval (f z) := by
    rw [dx,funext (fun x => he x (g z))]
    exact (HasDerivAt.fun_sum fun i _ => ((B i).hasDerivAt _).const_mul _).deriv
  have hw : dy F (f z) (g z) = ∑ i ∈ S, dy F (A i) (g z) * (B i).eval (f z) := by
    rw [dy,show F (f z) = _ from funext (he (f z))]
    exact (HasDerivAt.fun_sum fun i _ =>
      ((hr (A i)).diff _).hasDerivAt.mul_const _).deriv
  rw [hd,hw,sum_mul,sum_mul,← sum_add_distrib,funext (fun t => he (f t) (g t))]
  apply HasDerivAt.fun_sum
  intro i _
  have ht := (((hr (A i)).diff (g z)).hasDerivAt.comp z hg).fun_mul
    (((B i).hasDerivAt (f z)).comp z hf)
  convert ht using 1 <;> try rfl
  simp only [Function.comp_apply,dy]
  ring

end XY.Square.Shear
