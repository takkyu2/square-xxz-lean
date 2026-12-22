module

public import XXZ.LoomReflect

/-!
# The dot product covers all high parts and all virtual entries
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

def pair (X Y : High → Rows) :=
  middleLane 160 4693 (forward 160 address (payload X)) (backward 160 4693 address (other Y))

theorem pair_eq (X Y : High → Rows) : pair X Y = Board.grid X Y := by
  have hp (z : Index) : |payload X z| ≤ offset 64 := val_bound (by decide) _ _ _
  have hs (i : ℕ) : |Board.sign i| = 1 := by rw [Board.sign]; split <;> simp
  have hq (z : Index) : |other Y z| ≤ offset 64 := by
    rw [other,abs_mul,abs_mul,hs,hs,mul_one,one_mul]
    exact val_bound (by decide) _ _ _
  rw [pair,
    dot_result address_lt address_inj (by decide) (by decide) (by positivity) (by positivity)
      (by norm_num [Index,High,V,offset]) hp hq]
  simp only [Fintype.sum_prod_type,Board.grid,Board.measure,payload,other]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  ring

end Contraction

end XY.Square.Weld.Loom
