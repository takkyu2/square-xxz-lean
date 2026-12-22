module

public import XXZ.HelmEnds

/-!
# Transporting a strand past a neighboring pair of turns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Helm

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

def moved (a c x : Site L) := if x=c then a else x

structure Slide (e f : Edge L) (a b c : Site L) : Prop where
  first : ends e a b
  second : ends f b c
  apart : a ≠ c

theorem Slide.free (h : Slide e f a b c) : ¬Walls.incident e c :=
  h.first.avoid h.apart.symm h.second.distinct.symm
theorem Slide.out (h : Slide e f a b c) : ¬Walls.incident f a :=
  h.second.avoid h.first.distinct h.apart

theorem Slide.line (h : Slide e f a b c) (hx : ¬Walls.incident e x)
    (h₁ : bend e σ η) (h₂ : bend f η ξ) :
    η (moved a c x) = σ x := by
  have ht : σ x = η x := h₁.2.2 x hx
  rw [moved,ht]
  split
  · rename_i he
    rw [he,h.first.above h₁,h.second.below h₂]
  rfl

theorem Slide.stack (h : Slide e f a b c)
    (h₁ : bend e σ η) (h₂ : bend f η ξ) (h₃ : bend e ξ τ) :
    bend e σ τ := by
  refine ⟨h₁.1,h₃.2.1,?_⟩
  intro x hx
  refine (h₁.2.2 x hx).trans (Eq.trans ?_ (h₃.2.2 x hx))
  by_cases he : x=c
  · rw [he,← h.second.below h₂,← h.first.above h₁,← h.second.above h₂,← h.first.below h₃]
    exact h₂.2.2 a h.out
  exact h₂.2.2 x (h.second.avoid (fun he => hx (he.symm ▸ h.first.right)) he)

end XY.Square.Helm
