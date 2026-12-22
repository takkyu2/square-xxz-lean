module

public import XXZ.IceTrace

/-!
# Identity of the two major components in overlapping boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {B n q r : ℕ} [NeZero B] [NeZero n] [NeZero q] {m e : ℝ}

def major (n B : ℕ) [NeZero n] [NeZero B] (e : ℝ) (u : Story L N) (z : Mark L N) :=
  tag e (box (n*B) B u z)

theorem linked (h : B = q*r) (hp : 1/(q:ℝ)+2*e < m) (a : Dir)
    (u : Story L N) (z : Mark L N)
    (h0 : Dominant m e (box (n*B) B u z))
    (h1 : Dominant m e (box (n*B) B u (z+r • jump L N n a))) :
    major n B e u z = major n B e u (z+r • jump L N n a) := by
  by_contra hh
  have hi : part (n*B) B u (major n B e u z) (z+r • jump L N n a) ≤ e :=
    h1.small _ hh
  have hj : |part (n*B) B u (major n B e u z) z-m| ≤ e := h0.almost
  linarith [(abs_le.mp hj).1,section_drop (n:=n) h a u (major n B e u z) z]

end XY.Square.Ice
