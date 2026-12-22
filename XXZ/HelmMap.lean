module

public import XXZ.HelmRoute

/-!
# Spatial conditions for routing between arbitrary passing strands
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

variable {A : Finset (Site L)} {k : ℕ}

structure Map (A X : Finset (Site L)) (k : ℕ) : Prop where
  sub : A ⊆ X
  path : ∀ x ∈ A, ∀ y ∈ A, Walk A x y k
  route : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ without X x y, ∀ b ∈ without X x y,
    Walk (without X x y) a b k
  spare : ∀ b ∈ A, ∀ x y : Site L, ∃ e a, ends e a b ∧ a ∈ without X x y

theorem escaped (he : inside X e) (hx : ¬Walls.incident e x) (hy : ¬Walls.incident e y) :
    e.1 ∈ without X x y ∧ tip e ∈ without X x y :=
  ⟨mem_filter.mpr ⟨he.1,fun h => hx (.inl h),fun h => hy (.inl h)⟩,
    mem_filter.mpr ⟨he.2,fun h => hx (.inr h),fun h => hy (.inr h)⟩⟩

theorem Map.use (h : Map A X k) (hx : x ∈ A) (hy : y ∈ A)
    (he : inside X e) (h₁ : ¬Walls.incident e x) (h₂ : ¬Walls.incident e y)
    (hf : ends f a b) (ha : a ∈ without X x y) (hb : b ∈ without X x y)
    (hv : can X f x y n) : can X e x y (n+2*(k+1)) := by
  obtain ⟨ht,hu⟩ := escaped he h₁ h₂
  exact (h.route x hx y hy _ hu _ ha).route (.inl ⟨rfl,rfl⟩) hf ht hb hv

end XY.Square.Helm
