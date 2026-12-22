module

public import XXZ.CanalConserve

/-!
# Identification across a temporal face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)
variable {d : Gate L} {l : Letter L} {a b c : Config (Site L)}

theorem temporal {B A : Site L → ℝ} (h : Match d.slots σ τ)
    (he : ∀ x, x ∉ d.slots → B x = A x) (ha : ∀ x, x ∈ d.slots → a x = false) :
    dot ho B (combine σ a) - dot ho B σ = dot ho A (combine τ a) - dot ho A τ := by
  simp only [dot,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ d.slots
  · simp [current,combine,ha _ hx]
  simp only [current,combine,h x hx,he x hx]

theorem time_change {Q A B : Site L → ℝ} (he : ∀ x, δ * Q x = A x - B x)
    (σ : Config (Site L)) : δ * dot ho Q σ = dot ho A σ - dot ho B σ := by
  simp only [dot,Finset.mul_sum,← sum_sub_distrib,← mul_assoc,he,sub_mul]

end XY.Square.Canal
