module

public import XXZ.Model

/-!
# Optical fraction at nonzero minority density
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Optical weight in units of twice the hopping times the minority filling.
The saturation limits approach the endpoints from inside the density band. -/
def fraction (t K : ℝ) (a : Bool) (μ : ℝ) : ℝ :=
  drude t K μ a / (2 * t * min (filling t K μ) (1 - filling t K μ))

end XY.Square
