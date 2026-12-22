module

public import XXZ.TimeModel

/-!
# Transverse fluctuation observables and rate function
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Equal-time two-point function of i(b−b†) at the origin and x. -/
def spatialW (ω : State) (x : Cell) : ℂ :=
  ω [(0,false),(x,true)] + ω [(0,true),(x,false)] -
    ω [(0,false),(x,false)] - ω [(0,true),(x,true)]

/-- On-site imaginary-time correlation of the same Hermitian spin. -/
def temporalW (F : Word Cell → ℝ → State) (s : ℝ) : ℂ :=
  F [(0,false)] s [(0,true)] + F [(0,true)] s [(0,false)] -
    F [(0,false)] s [(0,false)] - F [(0,true)] s [(0,true)]

def logEnvelope (c s : ℝ) : ℝ :=
  Real.exp (-c * (Real.log (Real.exp 1 + s)) ^ ((3:ℝ)/5))

end XY.Square
