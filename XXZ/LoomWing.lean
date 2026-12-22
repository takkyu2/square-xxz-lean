module

public import XXZ.LoomRange

/-!
# The common outer three columns and their ordered transfer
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


abbrev Wing (α : Type) := α × α × α

def rowV (l r : Wing α) (x : α) : Rail α 6 :=
  ![l.1,l.2.1,l.2.2,x,r.2.2,r.2.1,r.1]

def rowH (l r : Wing α) (x y : α) : Rail α 7 :=
  ![l.1,l.2.1,l.2.2,x,y,r.2.2,r.2.1,r.1]

def railsV : (α × Wing α × Wing α) ≃ Rail α 6 where
  toFun u := rowV u.2.1 u.2.2 u.1
  invFun z := (z 3,(z 0,z 1,z 2),(z 6,z 5,z 4))
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

def railsH : ((α × α) × Wing α × Wing α) ≃ Rail α 7 where
  toFun u := rowH u.2.1 u.2.2 u.1.1 u.1.2
  invFun z := ((z 3,z 4),(z 0,z 1,z 2),(z 7,z 6,z 5))
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

def dress (A : Mat I) := p.S * A * p.S

def reach (m : Mat I) (x a b y : α) := p.M x a * dress p m * p.M b y

def wing (a b : Wing α) (x y : α) :=
  reach p (reach p (arm p a.1 a.2.1 b.2.1) a.2.2 a.2.1 b.2.1 b.2.2)
    x a.2.2 b.2.2 y

def clasp (A B : Mat I) := trace (A * p.S * B * p.S)

def joint (A B : Mat I) (x y z w : α) :=
  trace (A * p.S * p.M x y * p.S * B * p.S * p.M w z * p.S)

omit [Fintype α] in
theorem spanV (T : α → α → Mat I) (a b : Wing α) (x : α) :
    spanRows T (rowV a b x) = T a.1 a.2.1 * (T a.2.1 a.2.2 * (T a.2.2 x *
      (T x b.2.2 * (T b.2.2 b.2.1 * T b.2.1 b.1)))) := by
  simp [rowV,spanRows,List.ofFn_succ]

omit [Fintype α] in
theorem spanH (T : α → α → Mat I) (a b : Wing α) (x y : α) :
    spanRows T (rowH a b x y) = T a.1 a.2.1 * (T a.2.1 a.2.2 * (T a.2.2 x *
      (T x y * (T y b.2.2 * (T b.2.2 b.2.1 * T b.2.1 b.1))))) := by
  simp [rowH,spanRows,List.ofFn_succ]

end XY.Square.Weld.Loom
