module

public import XXZ.LoomAcross

/-!
# Projection on a row bit and recursion from the ends of the window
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


def projectBit (u : ℤ) (A : α → Mat I) (x y : α) :=
  ∑ z : Letter b k u, (p.M x z * A z * p.M z y)

def bounce (u : ℤ) (A : α → α → Mat I) (x y : α) :=
  projectBit p b k u (fun z => dress p (A z z)) x y

def near (u : ℤ) := projectBit p b k u p.L

def middle (u v : ℤ) := bounce p b k v (near p b k u)

omit [DecidableEq I] in
theorem reach_sum {J : Type} [Fintype J] (A : J → Mat I) (x a c y : α) :
    (∑ j, reach p (A j) x a c y) = reach p (∑ j, A j) x a c y := by
  simp only [reach,dress,Matrix.mul_sum,Matrix.sum_mul]

omit [DecidableEq I] in
theorem curtain_eq (l : Wing ℤ) (x y : α) :
    curtain p b k l x y = bounce p b k l.2.2 (middle p b k l.1 l.2.1) x y := by
  simp only [curtain,Fintype.sum_prod_type,wing,spread]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ (α:=Letter b k l.1)) (t:=univ (α:=Letter b k l.2.2))]
  rw [sum_comm]
  simp only [reach_sum]
  rfl

theorem letter_sum {R : Type} [AddCommMonoid R] (F : α → R) (u : ℤ) :
    (∑ i : Letter b k u, F i) = ∑ i : α, if b i k = u then F i else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_filter.mpr ⟨mem_univ _,i.2⟩)
    (fun i _ j _ he => Subtype.ext he) ?_ (fun i _ => rfl)
  intro i hi
  exact ⟨⟨i,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩

end XY.Square.Weld.Loom
