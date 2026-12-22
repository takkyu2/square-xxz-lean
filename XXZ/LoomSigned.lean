module

public import XXZ.LoomPackets

/-!
# Two signed words on the whole window of virtual rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {n w : ℕ}

open SquareBand.Gram

namespace Contraction
variable {I : Type} [Fintype I]

def directed (X : Packet) := loadBack X - 2 * loadBack (negative ∘ X)

def signed (X : Packet) (z : Index) := Board.sign z.2.1 * get X z * Board.sign z.2.2

theorem directed_eq (X : Packet) : directed X = backward 160 4693 address (signed X) := by
  rw [directed,loadBack_eq,loadBack_eq,backward,backward,backward,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc,← sub_mul]
  exact congrArg (· * _) (switch (X z.1) z.2.1 z.2.2)

def unpacked (X : Packet) (i : High) := splitRows 64 19 19 (X i)

theorem get_eq (X : Packet) (z : Index) : get X z = payload (unpacked X) z := by
  rw [payload,unpacked,split_at z.2.1.isLt z.2.2.isLt]
  rfl

theorem signed_eq (X : Packet) (z : Index) : signed X z = other (unpacked X) z := by
  rw [signed,other,get_eq]

def contribution (X Y : Packet) := middleLane 160 4693 (loadForward X) (directed Y)

theorem contribution_eq (X Y : Packet) :
    contribution X Y = Board.grid (unpacked X) (unpacked Y) := by
  rw [← pair_eq,contribution,pair,loadForward_eq,directed_eq,
    show get X = payload (unpacked X) from funext (get_eq _),
    show signed Y = other (unpacked Y) from funext (signed_eq _)]

abbrev PackTable := ℕ → ℕ → Packet

def view (X : PackTable) (i j : ℕ) : Packet := fun r =>
  if i < j then Lanes.transpose 64 19 5 5 (splitRows 64 19 19 (X j i r)) else X i j r

def rows (X : PackTable) (i j : ℕ) := unpacked (X i j)

theorem view_eq (X : PackTable) (i j : ℕ) :
    unpacked (view X i j) = Board.triangle (rows X) i j := by
  funext r
  rw [unpacked,view,Board.triangle]
  split
  · unfold rows unpacked trans Lanes.swap; rw [split_length]
  rfl

end Contraction

end XY.Square.Weld.Loom
