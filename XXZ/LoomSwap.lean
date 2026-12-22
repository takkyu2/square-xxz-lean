module

public import XXZ.LoomUnfold

/-!
# Reversing a branch exchanges the indices and transposes its matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)

variable {β : Type} [Fintype β] (f : Small → High → α ⊕ β)


omit [DecidableEq I] in
theorem arm_star (u x y : α) : (arm p u x y)ᴴ = arm p u y x := by
  simp only [arm,conjTranspose_mul,p.symm,(p.posL u).isHermitian.eq,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem reach_star (m : Mat I) (x a c y : α) :
    (reach p m x a c y)ᴴ = reach p mᴴ y c a x := by
  simp only [reach,dress,conjTranspose_mul,p.symm,p.herm,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem first_star (u : ℤ) (x y : Small) (h : High) :
    (firstBranch p b k f u x y h)ᴴ = firstBranch p b k f u y x h := by
  simp only [firstBranch,conjTranspose_sum,arm_star]

omit [DecidableEq I] in
theorem second_star (u : ℤ) (x y : Tail) (h : High) :
    (secondBranch p b k f u x y h)ᴴ = secondBranch p b k f u y x h := by
  simp only [secondBranch,conjTranspose_sum,reach_star,first_star]

omit [DecidableEq I] in
theorem leg_star (u : ℤ) (x y : Branch) (h : High) :
    (leg p b k f u x y h)ᴴ = leg p b k f u y x h := by
  simp only [leg,conjTranspose_sum,reach_star,second_star]

omit [DecidableEq I] in
theorem paired_inner (u v : ℤ) (x y : Visible) :
    paired p b k f u v x y =
      ∑ h, ∑ i, ∑ j, (leg p b k f u (atLeft x) (atLeft y) h) i j *
        (dress p (leg p b k f v (atRight x) (atRight y) h)) i j := by
  unfold paired clasp
  refine sum_congr rfl fun h _ => ?_
  rw [← leg_star,show (p.extend β).S = p.S from rfl]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p.S]
  simp only [dress,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial]
  exact sum_comm

end XY.Square.Weld.Loom
