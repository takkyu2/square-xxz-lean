module

public import XXZ.FilmColumn

/-!
# Two end contributions in whole-strip coordinates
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

def endTerm (F : Slab (Slots m) (Grid w m)) (B : Half (Slots m) (Row m))
    (b : Bool) : Mat (Whole w m) :=
  extremity w m b B.core -
  ∑ i, midGrid w m (F.port b i) * extremity w m b (B.port i)

theorem split_strip (F : Slab (Slots m) (Grid w m)) (B : Bool → Half (Slots m) (Row m)) :
    F.strip (B false) (B true) = midGrid w m F.core + ∑ b, endTerm F (B b) b := by
  simp only [Slab.strip,Bath.join,Slab.cap,Slab.half,endTerm,Fintype.sum_bool,
    extremity,midGrid,AlgHom.comp_apply,Bool.false_eq_true,ite_false,ite_true]
  have h₀ (P : Mat (Grid w m)) (N : Mat (Row m)) :
      onRight (Row m) _ (onLeft _ (Row m) P) * onLeft _ _ N =
        N ⊗ₖ (P ⊗ₖ (1 : Mat (Row m))) := tensor_rl _ _
  have h₁ (P : Mat (Grid w m)) (N : Mat (Row m)) :
      onRight (Row m) _ (onLeft _ (Row m) P) * onRight _ _ (onRight _ _ N) =
        onRight (Row m) _ (P ⊗ₖ N) := by rw [← map_mul,tensor_lr]
  simp only [h₀,h₁]
  simp only [← onRight_eq,← onLeft_eq,map_sub,map_add,map_sum]
  abel

end SquareBand.Film
