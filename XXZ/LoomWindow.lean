module

public import XXZ.LoomWing

/-!
# Exact local forms for a vertical and a horizontal seam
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


omit [DecidableEq I] in
theorem cycle_five (A B C D E F : Mat I) :
    trace (A * B * C * D * E * F) = trace (B * C * D * E * F * A) := by
  rw [trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

theorem localV {a b c d : Wing α} (hl : a.1 = b.1) (hr : c.1 = d.1) (x y : α) :
    p.localForm (rowV a c x) (rowV b d y) =
      clasp p (wing p b a y x) (wing p c d x y) := by
  rw [Bundle.localForm,spanV,spanV]
  simp only [Bundle.step,conjTranspose_mul,p.herm,p.symm,← Matrix.mul_assoc]
  rw [cycle_five]
  simp [clasp,wing,reach,dress,arm,Bundle.L,rowV,hl,hr,Matrix.mul_assoc]

theorem localH (a b : Wing α) (x y z w : α) :
    p.localForm (rowH a b x y) (rowH a b z w) =
      joint p (wing p a a z x) (wing p b b y w) x y z w := by
  rw [Bundle.localForm,spanH,spanH]
  simp only [Bundle.step,conjTranspose_mul,p.herm,p.symm,← Matrix.mul_assoc]
  rw [cycle_five]
  simp [joint,wing,reach,dress,arm,Bundle.L,rowH,Matrix.mul_assoc]

variable {U V : Type} [Fintype U] [Fintype V]

omit [DecidableEq I] in
theorem clasp_sum (a : U → Mat I) (b : V → Mat I) :
    (∑ i, ∑ j, clasp p (a i) (b j)) = clasp p (∑ i, a i) (∑ j, b j) := by
  simp only [clasp,Matrix.sum_mul,Matrix.mul_sum,trace_sum]; exact sum_comm

omit [DecidableEq I] in
theorem joint_sum (a : U → Mat I) (b : V → Mat I) (x y z w : α) :
    (∑ i, ∑ j, joint p (a i) (b j) x y z w) =
      joint p (∑ i, a i) (∑ j, b j) x y z w := by
  simp only [joint,Matrix.sum_mul,Matrix.mul_sum,trace_sum]; exact sum_comm

end XY.Square.Weld.Loom
