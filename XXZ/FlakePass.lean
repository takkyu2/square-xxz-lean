module

public import XXZ.FlakeUnit

/-!
# Absorbing sign entropy, dimension and the quadratic field penalty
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

variable {γ ε r b H A V : ℝ}

structure Scale (γ ε H r u : ℝ) : Prop where
  side : 1 ≤ r
  pos : 0 < u
  high : u ≤ 2*ε
  block : 4 ≤ γ*u^2*r
  global : 4*H*r^2 ≤ γ*u^2

theorem Scale.wide (h : Scale γ ε H r u) :
    4 ≤ slope γ u r*u*r^3 := by
  have hr : 0 < r := by linarith [h.side]
  have he : slope γ u r*u*r^3 = γ*u^2*r := by unfold slope; field_simp
  rw [he]; exact h.block

theorem Scale.tall (h : Scale γ ε H r u) : 4*H ≤ slope γ u r*u := by
  have hr : 0 < r := by linarith [h.side]
  rw [slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc γ,← sq]
  exact h.global

theorem Scale.account (f : Factor C γ ε) (h : Scale γ ε H r u)
    (hb : 0 < β) (hv : 0 < V) (hh : 1 ≤ β*H) (ha : A*r^3 ≤ β*V) :
    V+β*V*(C*(3*slope γ u r*r)^2)+A - β*V*slope γ u r*u ≤ -(β*V*H) := by
  have hr : 0 < r := by linarith [h.side]
  have ht : 4*A ≤ β*V*slope γ u r*u := by
    apply le_of_mul_le_mul_right _ (show 0 < r^3 by positivity)
    linear_combination 4*ha + β*V*h.wide
  linear_combination V*hh + ht/4 + (β*V/4)*(f.quad (u:=u) hr) + (β*V/2)*h.tall

end XY.Square.Sleet
