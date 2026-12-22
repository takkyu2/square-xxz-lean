module

public import XXZ.FilmSeam
public import XXZ.Sheet.Strip.Limit

/-!
# Physical spins and the two outside bits in one column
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

abbrev Col (w : ℕ) := Row w × Bool × Bool
abbrev Board (w m : ℕ) := Fin m → Col w
abbrev Whole (w m : ℕ) := Row m × Grid w m × Row m

def stack (w m : ℕ) : Board w m ≃ Whole w m where
  toFun x := (fun i => (x i).2.1,fun h i => (x i).1 h,fun i => (x i).2.2)
  invFun y i := (fun h => y.2.1 h i,y.1 i,y.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def midGrid (w m : ℕ) : Mat (Grid w m) →ₐ[ℝ] Mat (Whole w m) :=
  (onRight _ _).comp (onLeft _ _)

def extremity (w m : ℕ) (b : Bool) : Mat (Row m) →ₐ[ℝ] Mat (Whole w m) :=
  if b then (onRight _ _).comp (onRight _ _) else onLeft _ _

def phys (w : ℕ) (h : Fin w) : View (Col w) Bool :=
  (View.first _ _).comp (View.point Bool h)

def rail (w : ℕ) (b : Bool) : View (Col w) Bool :=
  (View.last _ _).comp (View.side _ b)

def dot (p : Fin m) (h : Fin w) (a : Axis) : Mat (Board w m) :=
  atOne p ((phys w h).op (letter a))

theorem stack_dot (p : Fin m) (h : Fin w) (a : Axis) :
    move (stack w m) (dot p h a) = midGrid w m (sideSpin p h a) := by
  rw [dot,atOne_op,phys,← View.op_comp,midGrid,AlgHom.comp_apply,
    onRight_eq,onLeft_eq,sideSpin,atOne_op,atOne_op,← View.last_op,← View.first_op,
    ← View.op_comp,← View.op_comp,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  simp only [View.comp,View.first,View.last,View.point,stack,Equiv.coe_fn_mk,
    funext_iff,Prod.ext_iff]
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,hg⟩,hc⟩
    refine ⟨fun i hi => ⟨fun j => ?_,hl i,hr i⟩,⟨hl p,hr p⟩,?_⟩
    · by_cases hj : j = h
      · exact hj.symm ▸ hc i hi
      exact hg _ hj _
    · exact fun j hj => hg _ hj _
  · rintro ⟨hx,⟨hl,hr⟩,hp⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,fun i hi => (hx i hi).1 _⟩
    · intro i; by_cases hi : i = p
      · exact hi.symm ▸ hl
      exact (hx i hi).2.1
    · intro i; by_cases hi : i = p
      · exact hi.symm ▸ hr
      exact (hx i hi).2.2
    · intro j hj i; by_cases hi : i = p
      · exact hi.symm ▸ hp j hj
      exact (hx i hi).1 _

end SquareBand.Film
