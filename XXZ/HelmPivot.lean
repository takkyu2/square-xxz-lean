module

public import XXZ.HelmCorner

/-!
# Changing the active edge at a common vertex away from both strands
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

theorem ends.bend (h : ends e a b) :
    Helm.bend e σ τ ↔
      σ a = σ b ∧ τ a = τ b ∧ ∀ x, x ≠ a → x ≠ b → σ x = τ x := by
  constructor
  · intro hh
    exact ⟨h.below hh,h.above hh,fun x hx hy => hh.2.2 x (h.avoid hx hy)⟩
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨h.equal.mpr h₁,h.equal.mpr h₂,?_⟩
  intro x hx
  exact h₃ x (fun he => hx (he.symm ▸ h.left)) (fun he => hx (he.symm ▸ h.right))

theorem copy (he : ends e a b) (hf : ends f a b) (hv : can X f x y n) :
    can X e x y n := by
  obtain ⟨w,hw⟩ := hv
  refine ⟨⟨w.r,w.s,w.data,w.good,?_⟩,hw⟩
  intro Q σ τ
  have hh := w.fits Q σ τ
  simpa only [drive,he.bend,hf.bend] using hh

theorem pivot (he : ends e a b) (hf : ends f b c) (hi : inside X e) (hj : inside X f)
    (hx : ¬Walls.incident e x) (hy : ¬Walls.incident e y)
    (hx' : ¬Walls.incident f x) (hy' : ¬Walls.incident f y)
    (hv : can X f x y n) : can X e x y (n+2) := by
  by_cases ha : a=c
  · subst c; exact (copy he hf.symm hv).mono (by omega)
  refine Slide.down ⟨he,hf,ha⟩ hi hj hx hy ?_
  rwa [moved,moved,ite_eq_right (show x ≠ c from fun h => hx' (h.symm ▸ hf.right)),
    ite_eq_right (show y ≠ c from fun h => hy' (h.symm ▸ hf.right))]

end XY.Square.Helm
