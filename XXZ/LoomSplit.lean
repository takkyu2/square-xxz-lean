module

public import XXZ.LoomPivot

/-!
# Two diagonal weights on opposite sides of the occupation cut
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

namespace Bid

variable {s : Bid n} {i j : ℕ}

def front (s : Bid n) (i : ℕ) := direct 27 112 n 11 (s.J i)

def back (s : Bid n) (j : ℕ) :=
  (s.t:ℤ)^2 * initial 27 112 n 11 n (s.J j) +
    ((s.u:ℤ)^2-(s.t:ℤ)^2) * initial 27 112 n 11 (n-s.d) (s.J j)

def gram (s : Bid n) (i j : ℕ) := middleLane 112 n (s.front i) (s.back j)

variable (h : s.Fits)
include h

theorem front_eq (i : ℕ) :
    s.front i = forward 112 (Fin.val (n:=n)) (fun k => s.Jn k i) := by
  rw [front,direct_eq (by decide) (by decide) h.size,← Fin.sum_univ_eq_sum_range]
  rfl

theorem back_eq (j : ℕ) :
    s.back j = backward 112 n (Fin.val (n:=n)) (fun k => s.part k * s.Jn k j) := by
  let f := fun k => s.Jn (n-1-k) j * (2:ℤ)^(112*k)
  have hp : (range n).filter (fun k => k < n-s.d) = range (n-s.d) := by
    ext k; simp only [mem_filter,mem_range]; omega
  rw [back,initial_eq (by decide) (by decide) h.size le_rfl,
    initial_eq (by decide) (by decide) h.size (Nat.sub_le n s.d)]
  change (s.t:ℤ)^2 * (∑ k ∈ range n, f k) +
    ((s.u:ℤ)^2-(s.t:ℤ)^2) * (∑ k ∈ range (n-s.d), f k) =
    ∑ k : Fin n, s.part k * s.Jn k j * (2:ℤ)^(112*(n-1-k.val))
  rw [← hp,sum_filter,mul_sum,mul_sum,← sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun k => s.part k * s.Jn k j * (2:ℤ)^(112*(n-1-k))) n]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  simp only [f,part,show n-1-(n-1-k) = k by omega]
  split <;> split <;> first | omega | ring

end Bid

end Board

end XY.Square.Weld.Loom
