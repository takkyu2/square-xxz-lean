module

public import XXZ.HelmCode

/-!
# Surrounding a word by two neighboring turns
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

def wrap (e f : Edge L) (w : List (Record L)) := ((f,true)::w) ++ [(e,true)]

theorem Slide.extend (h : Slide e f a b c) (hx : ¬Walls.incident e x)
    (hy : ¬Walls.incident e y)
    (hf : fulfills f (moved a c x) (moved a c y) r s w) :
    fulfills e x y r s (wrap e f w) := by
  intro Q σ τ
  rw [drive,wrap]
  simp only [finish,hf Q]
  constructor
  · rintro ⟨η,h₁,ξ,⟨h₂,hq⟩,h₃⟩
    rw [h.line hx h₁ h₂,h.line hy h₁ h₂] at hq
    exact ⟨h.stack h₁ h₂ h₃,hq⟩
  rintro ⟨h₀,hq⟩
  obtain ⟨η,h₁,h₂,h₃⟩ := h.insert h₀
  exact ⟨η,h₁,η,⟨h₂,by rwa [h.line hx h₁ h₂,h.line hy h₁ h₂]⟩,h₃⟩

theorem valid.wrap (h : valid X r s w) (he : inside X e) (hf : inside X f) :
    valid X r s (Helm.wrap e f w) := by
  refine ⟨?_,?_,?_⟩
  · intro m hm
    simp only [Helm.wrap,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with (rfl|hm)|rfl
    · exact hf
    · exact h.1 m hm
    exact he
  · intro g hg
    exact h.2.1 g (by simpa [Helm.wrap] using hg)
  simpa [Helm.wrap] using h.2.2

end XY.Square.Helm
