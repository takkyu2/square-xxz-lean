module

public import XXZ.DrivePair

/-!
# Joining two chords with one negative W square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

def bend (x y z : X) := (W x-W y) - (W y-W z)

theorem x_jacobi (x y : X) (v : Wave X) :
    mass ((pauliX x+pauliX y) *ᵥ v) + mass ((pauliX x-pauliX y) *ᵥ v) = 4*mass v := by
  rw [add_mulVec,sub_mulVec,jacobi,x_mass,x_mass]
  ring

theorem w_jacobi (x y z : X) (v : Wave X) :
    mass ((W x-W z) *ᵥ v) + mass (bend x y z *ᵥ v) =
      2*(mass ((W x-W y) *ᵥ v)+mass ((W y-W z) *ᵥ v)) := by
  rw [bend,sub_mulVec (W x-W y),← jacobi,← add_mulVec,sub_add_sub_cancel]

theorem triangle (x y z : X) (v : Wave X) (a : ℝ) :
    2*a*chord x y v + 2*a*chord y z v + 2*a*mass ((pauliX x+pauliX y) *ᵥ v) +
      2*a*mass ((pauliX y+pauliX z) *ᵥ v) + a*mass ((pauliX x-pauliX z) *ᵥ v) +
      -a*mass (bend x y z *ᵥ v) + -16*a*mass v = a*chord x z v := by
  simp only [chord_parts]
  linear_combination 2*a*x_jacobi x y v + 2*a*x_jacobi y z v - a*w_jacobi x y z v

end XY.Square.Drive
