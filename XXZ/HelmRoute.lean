module

public import XXZ.HelmChain

/-!
# Routing a pair with two protected strands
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

def without (X : Finset (Site L)) (x y : Site L) :=
  X.filter fun z => x ≠ z ∧ y ≠ z

theorem safe (he : ends e a b) (ha : a ∈ without X x y) (hb : b ∈ without X x y) :
    inside X e ∧ ¬Walls.incident e x ∧ ¬Walls.incident e y := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp ha
  obtain ⟨h₄,h₅,h₆⟩ := mem_filter.mp hb
  exact ⟨he.inside h₁ h₄,he.avoid h₂ h₅,he.avoid h₃ h₆⟩

theorem Walk.route {k : ℕ}
    (h : Walk (without X x y) b c n) (he : ends e a b) (hf : ends f c d)
    (ha : a ∈ without X x y) (hd : d ∈ without X x y)
    (hv : can X f x y k) : can X e x y (k+2*(n+1)) := by
  induction h generalizing a e with
  | stop h =>
    obtain ⟨h₁,h₂,h₃⟩ := safe he ha h
    obtain ⟨h₄,h₅,h₆⟩ := safe hf h hd
    exact (pivot he hf h₁ h₄ h₂ h₃ h₅ h₆ hv).mono (by omega)
  | step hh hg ht ih =>
    obtain ⟨h₁,h₂,h₃⟩ := safe he ha hh
    obtain ⟨h₄,h₅,h₆⟩ := safe hg hh ht.left
    exact (pivot he hg h₁ h₄ h₂ h₃ h₅ h₆ (ih hg hf hh)).mono (by omega)

end XY.Square.Helm
