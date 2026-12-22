module

public import XXZ.LoomSigned

/-!
# Crossing two indexed branch tables and a second truncation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open Contraction
open SquareBand.Gram


structure StripLabels where
  path : ℕ → Branch
  lookup : ℕ → ℕ

namespace StripLabels

def label (L : StripLabels) (i : ℕ) := L.path (L.lookup i)
def same (L R : StripLabels) (i : ℕ) := (L.label i).1 == (R.label i).1
def visible (L R : StripLabels) (i : ℕ) : Visible :=
  ((L.label i).1,(L.label i).2,(R.label i).2)

def fits (L : StripLabels) (n m : ℕ) := Test.each n fun i => Nat.blt (L.lookup i) m

end StripLabels

abbrev Words := ℕ → ℕ

def level (H : Words) (i j : ℕ) :=
  if i < j then entry 64 (H j) i else entry 64 (H i) j

theorem level_comm (H : Words) (i j : ℕ) : level H i j = level H j i := by
  rw [level,level]; split <;> split <;> first | rfl | omega | simp [show i = j by omega]

def rawCross (X Y : PackTable) (L R : StripLabels) (i j : ℕ) :=
  contribution (view X (L.lookup i) (L.lookup j)) (view Y (R.lookup i) (R.lookup j))

def precision : ℝ := 31 / 10^20

theorem crossing_close {x : ℝ} {z : ℤ}
    (he : |x - (z : ℝ)/2^138| ≤ 3/10^19) :
    |x - ((z / 2^69 : ℤ) : ℝ) / 2^69| ≤ precision := by
  have h := floor_error z (2^69) (by positivity)
  push_cast at h
  rw [abs_le] at he h ⊢
  unfold precision
  constructor <;> norm_num at * <;> linarith

end Board

end XY.Square.Weld.Loom
