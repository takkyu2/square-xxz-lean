module

public import XXZ.FilmRail
public import XXZ.FilmAverage

/-!
# Local spins in an open window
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
variable {w : ℕ}

theorem enter (i : Starts m n) (p : Fin n) (M : Mat X) :
    insert (segment X i) (atOne p M) = atOne (index i p) M := by
  rw [insert_interval,atOne_op,atOne_op,← View.op_comp]
  ext x y
  have he : ((View.interval X i).comp (View.point X p)).same x y ↔
      (View.point X (index i p)).same x y := by
    constructor
    · rintro ⟨ho,hi⟩ j hj
      by_cases h : j ∈ Set.range (index i)
      · obtain ⟨j,rfl⟩ := h
        exact hi j (fun e => hj (congrArg _ e))
      exact ho j h
    · intro h
      exact ⟨fun j hj => h _ (fun e => hj ⟨p,e.symm⟩),
        fun j hj => h _ (fun e => hj (index_injective i e))⟩
  rw [View.op_apply,View.op_apply]
  split_ifs <;> first | rfl | tauto

theorem lift_insert (i : Starts m n) (M : Mat (Fin n → X)) :
    Bath.lift i M = insert (segment X i) M := by rw [View.lift_op,insert_interval]

theorem lift_dot (i : Starts m n) (p : Fin n) (h : Fin w) (a : Axis) :
    insert (segment (Col w) i) (dot p h a) = dot (index i p) h a :=
  enter i p _

def link (j : Weights) (p q : Fin m) (h l : Fin w) : Mat (Board w m) :=
  ∑ a, j a • (dot p h a * dot q l a)

theorem lift_link (i : Starts m n) (j : Weights) (p q : Fin n) (h l : Fin w) :
    insert (segment (Col w) i) (link j p q h l) = link j (index i p) (index i q) h l := by
  simp only [link,map_sum,map_smul,map_mul,lift_dot]

theorem stack_link (j : Weights) (p q : Fin m) (h l : Fin w) :
    move (stack w m) (link j p q h l) = midGrid w m (edge j p q h l) := by
  simp only [link,map_sum,map_smul,map_mul,stack_dot,edge]

end SquareBand.Film
