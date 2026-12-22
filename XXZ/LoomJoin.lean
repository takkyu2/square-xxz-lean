module

public import XXZ.LoomStep

/-!
# Contraction of the two central sites in either order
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


omit [DecidableEq I] in
theorem joint_eq (A B : Mat I) (x y z w : α) :
    joint p A B x y z w =
      trace ((p.M w z * dress p A * p.M x y) * dress p B) := by
  rw [joint,trace_mul_comm _ p.S,dress,dress]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (p.M w z)]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem joint_swap (A B : Mat I) (x y : α) :
    joint p A B x y x y = joint p B A y x y x := by
  have he (P Q : Mat I) (u v : α) :
      joint p P Q u v u v = trace ((dress p P * p.M u v) * (dress p Q * p.M v u)) := by
    rw [joint,trace_mul_comm _ p.S]
    simp only [dress,Matrix.mul_assoc]
  rw [he,he,trace_mul_comm]

omit [DecidableEq I] in
theorem massH_flip (l r : Wing ℤ) (u v : ℤ) :
    massH p b k l r u v = massH p b k r l v u := by
  rw [massH,massH,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact joint_swap p _ _ _ _

omit [DecidableEq I] in
theorem massH_proj (l r : Wing ℤ) (u v : ℤ) :
    massH p b k l r u v =
      ∑ y : Letter b k v, trace (bounce p b k u (curtain p b k l) y y *
        dress p (curtain p b k r y y)) := by
  rw [massH,sum_comm]
  simp only [joint_eq,bounce,projectBit,Matrix.sum_mul,trace_sum]

omit [DecidableEq I] in
theorem massV_proj (l r : Wing ℤ) (u : ℤ) :
    massV p b k l r u = ∑ x : Letter b k u,
      trace (dress p (curtain p b k l x x) * curtain p b k r x x) := by
  rw [massV]
  refine sum_congr rfl fun x _ => ?_
  rw [clasp,trace_mul_comm _ p.S]
  simp only [dress,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem movement_proj {A : Type} [Fintype A] (f g : A → α) (l r : Wing ℤ) :
    movement p (b:=b) (k:=k) f g l r =
      ∑ j, trace ((∑ i, p.M (f j) (g i) * dress p (curtain p b k l (g i) (f i)) *
        p.M (f i) (g j)) * dress p (curtain p b k r (g j) (f j))) := by
  rw [movement,sum_comm]
  simp only [joint_eq,Matrix.sum_mul,trace_sum]

end XY.Square.Weld.Loom
