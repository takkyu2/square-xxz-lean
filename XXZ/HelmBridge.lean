module

public import XXZ.HelmStack

/-!
# Extending both boundary colorings through a slide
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

theorem Slide.insert (h : Slide e f a b c) (h₀ : bend e σ τ) :
    ∃ η, bend e σ η ∧ bend f η η ∧ bend e η τ := by
  let η : Config (Site L) := fun x => if Walls.incident e x then σ c else σ x
  have h₁ : η e.1 = η (tip e) := by simp [η,Walls.incident]
  have h₂ : η f.1 = η (tip f) := h.second.equal.mpr (by simp [η,h.first.right])
  refine ⟨η,⟨h₀.1,h₁,?_⟩,⟨h₂,h₂,fun _ _ => rfl⟩,⟨h₁,h₀.2.1,?_⟩⟩
  · intro x hx
    simp [η,hx]
  intro x hx
  exact (ite_eq_right hx).trans (h₀.2.2 x hx)

theorem Slide.avoids (h : Slide e f a b c) (hx : ¬Walls.incident e x) :
    ¬Walls.incident f (moved a c x) := by
  rw [moved]
  split
  · exact h.out
  rename_i hn
  exact h.second.avoid (fun he => hx (he.symm ▸ h.first.right)) hn

theorem Slide.distinct (h : Slide e f a b c) (hx : ¬Walls.incident e x)
    (hy : ¬Walls.incident e y) (hne : x ≠ y) : moved a c x ≠ moved a c y := by
  unfold moved
  split_ifs with h₁ h₂
  · exact (hne (h₁.trans h₂.symm)).elim
  · exact fun he => hy (he ▸ h.first.left)
  · exact fun he => hx (he.symm ▸ h.first.left)
  exact hne

end XY.Square.Helm
