module

public import XXZ.FilmColumn

/-!
# Auxiliary operators attached to arbitrary consecutive windows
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


def outside (w : ℕ) (b : Bool) (M : Mat (Row m)) : Mat (Board w m) :=
  (View.each (Fin m) (rail w b)).op M

theorem stack_rail (w : ℕ) (b : Bool) (M : Mat (Row m)) :
    move (stack w m) (outside w b M) = extremity w m b M := by
  cases b
  · rw [outside,extremity,ite_eq_right (by decide),onLeft_eq,← View.first_op]
    apply move_view _ (fun _ => rfl)
    intro x y
    simp only [View.first,View.each,rail,View.comp,View.side,View.last,stack,
      Equiv.coe_fn_mk,Prod.ext_iff,funext_iff,Bool.false_eq_true,ite_false]
    exact ⟨fun h i => ⟨fun j => h.1 j i,h.2 i⟩,fun h => ⟨fun j i => (h i).1 j,fun i => (h i).2⟩⟩
  · rw [outside,extremity,ite_eq_left rfl,AlgHom.comp_apply,onRight_eq,onRight_eq,
      ← View.last_op,← View.last_op,← View.op_comp]
    apply move_view _ (fun _ => rfl)
    intro x y
    simp only [View.first,View.each,rail,View.comp,View.side,View.last,stack,
      Equiv.coe_fn_mk,funext_iff,ite_true]
    exact ⟨fun h i => ⟨fun j => h.2 j i,h.1 i⟩,fun h => ⟨fun i => (h i).2,fun j i => (h i).1 j⟩⟩

theorem read_same (w : ℕ) (b : Bool) (x y : Col w) :
    (rail w b).same x y ∧ (rail w b).read x = (rail w b).read y ↔ x = y := by
  cases b <;> simp only [rail,View.comp,View.first,View.last,View.side,Prod.ext_iff,
    Bool.false_eq_true,ite_true,ite_false] <;> tauto

theorem within (w : ℕ) (b : Bool) (i : Starts m n) (M : Mat (Row n)) :
    insert (segment (Col w) i) (outside w b M) =
      outside w b (insert (segment Bool i) M) := by
  rw [outside,outside,insert_interval,insert_interval,← View.op_comp,← View.op_comp]
  ext x y
  rw [View.op_apply,View.op_apply]
  have he :
      ((View.interval (Col w) i).comp (View.each (Fin n) (rail w b))).same x y ↔
        ((View.each (Fin m) (rail w b)).comp (View.interval Bool i)).same x y := by
    simp only [View.comp,View.interval,View.each]
    constructor
    · rintro ⟨ho,hi⟩
      have hu (p : Fin m) : (rail w b).same (x p) (y p) := by
        by_cases hp : p ∈ Set.range (index i)
        · obtain ⟨p,rfl⟩ := hp
          exact hi p
        exact ((read_same w b _ _).mpr (ho p hp)).1
      exact ⟨hu,fun p hp => congrArg _ (ho p hp)⟩
    · rintro ⟨hi,ho⟩
      exact ⟨fun p hp => (read_same w b _ _).mp ⟨hi p,ho p hp⟩,fun p => hi _⟩
  split_ifs with h h' h' <;> first | rfl | tauto

end SquareBand.Film
