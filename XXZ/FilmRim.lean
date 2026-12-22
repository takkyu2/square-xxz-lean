module

public import XXZ.FilmAttach
public import XXZ.FilmLift

/-!
# Transporting every auxiliary charge to its opening on the strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


def unitCost (w : ℕ) [NeZero w] (z : Fin n) (j : Weights) (K A : Data n)
    (d b : Bool) (a : Axis) : Mat (Board w n) :=
  j a • (outside w b (K d b a) - dot z (tip w b) a * outside w b (A d b a))

def rim (w : ℕ) [NeZero w] (z : Fin n) (j : Weights) (K A : Data n)
    (d : Bool) : Mat (Board w n) := ∑ b, ∑ a, unitCost w z j K A d b a

def term (w : ℕ) [NeZero w] (z : Fin n) (j : Weights) (K A : Data n)
    (b : Bool) (i : Slots m) : Mat (Whole w m) :=
  j i.2 • (extremity w m b (supply z K b i) -
    midGrid w m (sideSpin i.1 (tip w b) i.2) * extremity w m b (supply z A b i))

theorem set_cost (w : ℕ) [NeZero w] (z : Fin n) (j : Weights) (K A : Data n)
    (b : Bool) (a : Axis) (i : Starts m n) :
    move (stack w m) (Bath.lift i (unitCost w z j K A (Strip.shift false i.val) b a)) =
      term w z j K A b (center z i,a) := by
  rw [unitCost,lift_insert]
  simp only [map_smul,map_sub,map_mul,within,lift_dot,stack_rail,stack_dot,
    term,supply_at]
  rfl


theorem set_rim (w m : ℕ) [NeZero w] (z : Fin n) (j : Weights) (K A : Data n) :
    move (stack w m) (Strip.issue m (rim w z j K A)) =
      ∑ b, ∑ i : Slots m, term w z j K A b i := by
  have hs (i : Starts m n) :
      move (stack w m) (Bath.lift i (rim w z j K A (Strip.shift false i.val))) =
        ∑ b, ∑ a, term w z j K A b (center z i,a) := by
    simp only [rim,lift_insert,map_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [← lift_insert,set_cost]
  rw [Strip.issue,map_sum]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_of_injective _ (inj z m)
  · intro p hp
    simp only [term,supply_none _ _ _ hp,map_zero,mul_zero,sub_zero,smul_zero,sum_const_zero]
  · intro i; rfl

end SquareBand.Film
