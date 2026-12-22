module

public import XXZ.HelmStart

/-!
# Joining two passing strands at distance two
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

theorem corner (h : Slide e f a b y) (hx : ¬Walls.incident e x)
    (hg : ends g x b) (he : inside X e) (hf : inside X f) (hi : inside X g) :
    can X e x y 3 := by
  have hc : valid X x b [(g,false),(f,true),(e,true)] := by
    simp [valid,hi,hf,he,hg]
  refine ⟨⟨x,b,[(g,false),(f,true),(e,true)],hc,?_⟩,le_rfl⟩
  intro Q σ τ
  simp only [drive,observe]
  constructor
  · rintro ⟨η,h₁,hq,ξ,h₂,τ,h₃,rfl⟩
    refine ⟨h.stack h₁ h₂ h₃,?_⟩
    rw [h₁.2.2 x hx,h₁.2.2 y h.free,← h.second.below h₂]
    exact hq
  rintro ⟨h₀,hq⟩
  obtain ⟨η,h₁,h₂,h₃⟩ := h.insert h₀
  refine ⟨η,h₁,?_,η,h₂,τ,h₃,rfl⟩
  rwa [h.second.below h₂,← h₁.2.2 x hx,← h₁.2.2 y h.free]

end XY.Square.Helm
