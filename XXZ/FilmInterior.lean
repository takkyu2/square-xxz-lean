module

public import XXZ.FilmLift

/-!
# All physical bonds in one-column and two-column windows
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


def interior (w : ℕ) (j : Weights) : Mat (Board w 1) :=
  -(∑ i : Span w, link j 0 0 (fromIx i) (toIx i))
def neighbor (w : ℕ) (j : Weights) : Mat (Board w 2) :=
  -(∑ h : Fin w, link j 0 1 h h)

theorem set_interior (w m : ℕ) (j : Weights) :
    move (stack w m) (Strip.issue m (fun _ => interior w j)) =
      -(∑ p : Fin m, ∑ i : Span w, midGrid w m (edge j p p (fromIx i) (toIx i))) := by
  have h (i : Starts m 1) : index i (0 : Fin 1) = (i : Fin m) := rfl
  simp only [Strip.issue,lift_insert,interior,map_sum,map_neg,lift_link,stack_link,h,
    Finset.sum_neg_distrib]
  rfl

theorem set_neighbor (w m : ℕ) (j : Weights) :
    move (stack w m) (Strip.issue m (fun _ => neighbor w j)) =
      -(∑ i : Span m, ∑ h : Fin w, midGrid w m (edge j (fromIx i) (toIx i) h h)) := by
  have h (i : Starts m 2) : index i (0 : Fin 2) = fromIx (n := m) i := rfl
  have l (i : Starts m 2) : index i (1 : Fin 2) = toIx (n := m) i := rfl
  simp only [Strip.issue,lift_insert,neighbor,map_sum,map_neg,lift_link,stack_link,h,l,
    Finset.sum_neg_distrib]
  rfl

theorem physical (w m : ℕ) [NeZero w] {j : Weights} (hj : ∀ a, 0 ≤ j a) :
    move (stack w m) (Strip.issue m (fun _ => interior w j) +
      Strip.issue m (fun _ => neighbor w j)) =
        midGrid w m (grow (line j m) w).core := by
  rw [map_add,set_interior,set_neighbor,grow_edge hj]
  simp only [map_neg,map_sum,map_add,neg_add]
  rw [add_comm]
  congr 2 <;> exact sum_comm

end SquareBand.Film
