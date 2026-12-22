module

public import XXZ.LoomTotals

/-!
# Eliminating the two external columns of an interior bond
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


def arm (u x y : α) := p.M x u * p.L u * p.M u y

def env (x y : α) := ∑ u, arm p u x y

def midV (x y : α) := trace (env p y x * p.S * env p x y * p.S)

def midH (x y a b : α) :=
  trace (env p a x * p.S * p.M x y * p.S * env p y b * p.S * p.M b a * p.S)

omit [Fintype α] in
theorem span2 (T : α → α → Mat I) (u x v : α) :
    spanRows T (n:=2) ![u,x,v] = T u x * T x v := by
  simp [spanRows,List.ofFn_succ]

omit [Fintype α] in
theorem span3 (T : α → α → Mat I) (u x y v : α) :
    spanRows T (n:=3) ![u,x,y,v] = T u x * (T x y * T y v) := by
  simp [spanRows,List.ofFn_succ]

theorem three (u x y v : α) :
    p.localForm (n:=2) ![u,x,v] ![u,y,v] =
    trace (arm p u y x * p.S * arm p v x y * p.S) := by
  rw [Bundle.localForm,span2,span2]
  simp only [Bundle.step,conjTranspose_mul,p.herm,p.symm,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (p.M y u)]
  simp [arm,Bundle.L,Matrix.mul_assoc]

theorem four (u x y a b v : α) :
    p.localForm (n:=3) ![u,x,y,v] ![u,a,b,v] =
    trace (arm p u a x * p.S * p.M x y * p.S * arm p v y b * p.S * p.M b a * p.S) := by
  rw [Bundle.localForm,span3,span3]
  simp only [Bundle.step,conjTranspose_mul,p.herm,p.symm,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (p.M a u)]
  simp [arm,Bundle.L,Matrix.mul_assoc]

theorem three_sum (x y : α) :
    (∑ u : α, ∑ v : α, p.localForm (n:=2) ![u,x,v] ![u,y,v]) = midV p x y := by
  simp only [three,midV,env,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  exact sum_comm

theorem four_sum (x y a b : α) :
    (∑ u : α, ∑ v : α, p.localForm (n:=3) ![u,x,y,v] ![u,a,b,v]) = midH p x y a b := by
  simp only [four,midH,env,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  exact sum_comm

end XY.Square.Weld.Loom
