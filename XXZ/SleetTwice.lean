module

public import XXZ.SleetFixed

/-!
# The eight translates of a smaller prism in a dyadic decomposition
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {D : ℕ}

def twice (D R : ℕ) : Facet.Grid 2 2 2 × Facet.Grid D R R ≃ Facet.Grid (2*D) (2*R) (2*R) where
  toFun z := (finProdFinEquiv (z.1.1,z.2.1),finProdFinEquiv (z.1.2.1,z.2.2.1),
    finProdFinEquiv (z.1.2.2,z.2.2.2))
  invFun u := (((finProdFinEquiv.symm u.1).1,(finProdFinEquiv.symm u.2.1).1,
    (finProdFinEquiv.symm u.2.2).1),((finProdFinEquiv.symm u.1).2,
    (finProdFinEquiv.symm u.2.1).2,(finProdFinEquiv.symm u.2.2).2))
  left_inv z := by simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv u := by simp only [Prod.mk.eta,Equiv.apply_symm_apply]

def corner (L N D R : ℕ) [NeZero N] (i : Facet.Grid 2 2 2) :=
  offset L N (D*i.1.val) (R*i.2.1.val) (R*i.2.2.val)

theorem twice_span (L N : ℕ) [NeZero N] (i : Facet.Grid 2 2 2) (j : Facet.Grid D R R) :
    span L N (twice D R (i,j)) = corner L N D R i + span L N j := by
  change offset L N (j.1.val + D*i.1.val) (j.2.1.val + R*i.2.1.val) (j.2.2.val + R*i.2.2.val) = _
  simp only [corner,span,offset,add_smul]
  abel

theorem twice_mild (ho : 2 ∣ L+3) (D R : ℕ) (v : Film L N) (z : Mark L N) :
    mild ho (2*D) (2*R) v z =
      uniform (fun i : Facet.Grid 2 2 2 => mild ho D R v (z + corner L N D R i)) := by
  rw [mild,via (twice D R)]
  simp only [twice_span,← add_assoc,mild]

end XY.Square.Sleet
