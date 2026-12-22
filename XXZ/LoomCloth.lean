module

public import XXZ.LoomDeposit
public import XXZ.Lace.Across

/-!
# The two vertical targets suffice after adjoining zero-weight letters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Weft

open Lace Board Finset

def strip := Lace.board.large allRead.accepted

def price (k : ℕ) : ℝ :=
  if k = 0 then 132421244128/10^12 else 132309243658/10^12

theorem lower (hx : strip.Into Lace.board.readAll 0 1 (price 0))
    (hy : strip.Into Lace.board.readAll 8 7 (price 8)) :
    1.273432 < Csquare := by
  refine strip.height_nine Lace.board.readAll (system.extendReady ready)
    (system.extendAllowed Lace.board.display hiddenBit permitted extraBits extraCut)
    ?_ ?_ ⟨internalH,internalV,edges,price,?_,?_,?_,?_,hx,hy,?_⟩
  · exact le_trans (system.extendNorm (β:=Fin 512)).le norm_le
  · exact le_trans particles (system.extendPopulation (β:=Fin 512) Lace.board.display hiddenBit 8).ge
  · exact fun k hk => system.extendBond _ hiddenBit (interiorH k hk)
  · exact fun k hk => system.extendBond _ hiddenBit (interiorV k hk)
  · exact system.extendAcross _ hiddenBit ready horizontal0
  · exact system.extendAcross _ hiddenBit ready horizontal8
  change 2.6535044 ≤ ((∑ k ∈ Ico 1 8, internalH k) + edges 0 + edges 8) +
    ((∑ k ∈ Ico 1 7, internalV k) + price 0 + price 8)
  norm_num [edges,price]
  linarith only [internal_sum]

end Weft

end XY.Square.Weld.Loom
