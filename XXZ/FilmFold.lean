module

public import XXZ.FilmPoint
public import XXZ.FilmOrder

/-!
# Point insertions on opposite sides of a reflection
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


def fold (n : ℕ) (X : Type) : (Fin (n+n) → X) ≃ (Fin n → X) × (Fin n → X) :=
  ((unfoldRow n).symm.arrowCongr (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem move_west (i : Fin n) (A : Mat X) :
    move (fold n X) (atOne (west i) A) =
      onLeft (Fin n → X) (Fin n → X) (atOne i A) := by
  rw [atOne_op,atOne_op,onLeft_eq,← View.first_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  change ((fun j => x (east j)) = (fun j => y (east j)) ∧
    (∀ j, j ≠ i → x (west j) = y (west j))) ↔
    ∀ j, j ≠ west i → x j = y j
  constructor
  · rintro ⟨he,hw⟩ j hj
    obtain ⟨j,rfl⟩ := (unfoldRow n).surjective j
    cases j with
    | inl j => exact hw j (fun e => hj (by rw [unfold_west,e]))
    | inr j => exact congrFun he j
  · intro h
    refine ⟨funext fun j => h _ ?_,fun j hj => h _ ?_⟩
    · exact fun e => Sum.inr_ne_inl ((unfoldRow n).injective (show unfoldRow n (.inr j) = unfoldRow n (.inl i) from e))
    · exact fun e => hj (Sum.inl.inj ((unfoldRow n).injective (show unfoldRow n (.inl j) = unfoldRow n (.inl i) from e)))

theorem move_east (i : Fin n) (A : Mat X) :
    move (fold n X) (atOne (east i) A) =
      onRight (Fin n → X) (Fin n → X) (atOne i A) := by
  rw [atOne_op,atOne_op,onRight_eq,← View.last_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  change ((fun j => x (west j)) = (fun j => y (west j)) ∧
    (∀ j, j ≠ i → x (east j) = y (east j))) ↔
    ∀ j, j ≠ east i → x j = y j
  constructor
  · rintro ⟨he,hw⟩ j hj
    obtain ⟨j,rfl⟩ := (unfoldRow n).surjective j
    cases j with
    | inr j => exact hw j (fun e => hj (by rw [unfold_east,e]))
    | inl j => exact congrFun he j
  · intro h
    refine ⟨funext fun j => h _ ?_,fun j hj => h _ ?_⟩
    · exact fun e => Sum.inl_ne_inr ((unfoldRow n).injective (show unfoldRow n (.inl j) = unfoldRow n (.inr i) from e))
    · exact fun e => hj (Sum.inr.inj ((unfoldRow n).injective (show unfoldRow n (.inr j) = unfoldRow n (.inr i) from e)))

end SquareBand.Film
