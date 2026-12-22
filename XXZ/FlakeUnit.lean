module

public import XXZ.FlakeTrail

/-!
# Small common slope for temporal and spatial tests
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

variable {γ ε r b H : ℝ}

structure Factor (C γ ε : ℝ) : Prop where
  cap : 36*C*γ ≤ 1
  pos : 0 < γ
  limit : γ ≤ 1/48
  small : ε ≤ 1
  eps : 0 < ε

def slope (γ u r : ℝ) := γ*u/r^2

theorem Factor.low (h : Factor C γ ε) (hu : 0 < u) (hr : 1 ≤ r) :
    0 < slope γ u r := by
  have := h.pos
  unfold slope
  positivity

theorem Factor.range (h : Factor C γ ε) (hu : 0 < u) (hl : u ≤ 2*ε) (hr : 1 ≤ r) :
    3*slope γ u r*r ≤ 1/8 := by
  have hg := h.pos
  have hh : 0 < r := by linarith
  have he : 3*slope γ u r*r = 3*γ*u/r := by unfold slope; field_simp
  rw [he,div_le_iff₀ hh]
  nlinarith [h.limit,h.small]

theorem Factor.quad (h : Factor C γ ε) (hr : 0 < r) :
    4*(C*(3*slope γ u r*r)^2) ≤ slope γ u r*u := by
  have he : 4*(C*(3*slope γ u r*r)^2) = 36*C*γ*(slope γ u r*u) := by
    unfold slope
    field_simp
    ring
  rw [he]
  apply mul_le_of_le_one_left _ h.cap
  rw [slope,div_mul_eq_mul_div,mul_assoc,← sq]
  have := h.pos
  positivity

end XY.Square.Sleet
