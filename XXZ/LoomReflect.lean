module

public import XXZ.LoomSlice

/-!
# Addresses of the 4693 entries of one branch pair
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

abbrev Index := High × V × V

def address (z : Index) := 361*z.1.val + 19*z.2.1.val + z.2.2.val

theorem address_lt (z : Index) : address z < 4693 := by
  rcases z with ⟨i,j,k⟩; unfold address; dsimp; omega

theorem address_inj : Function.Injective address := by
  rintro ⟨i,j,k⟩ ⟨x,y,z⟩ h
  simp only [address] at h
  exact Prod.ext (Fin.ext (by dsimp; omega))
    (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

def payload (X : High → Rows) (z : Index) := val 64 (X z.1) z.2.1 z.2.2

def other (X : High → Rows) (z : Index) :=
  Board.sign z.2.1 * payload X z * Board.sign z.2.2

end Contraction

end XY.Square.Weld.Loom
