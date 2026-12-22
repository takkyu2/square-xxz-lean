module

public import XXZ.HelmPush

/-!
# Joining passing strands on opposite ends of one edge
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

theorem Slide.down (h : Slide e f a b c) (he : inside X e) (hf : inside X f)
    (hx : ¬Walls.incident e x) (hy : ¬Walls.incident e y)
    (hv : can X f (moved a c x) (moved a c y) n) : can X e x y (n+2) := by
  obtain ⟨w,hw⟩ := hv
  exact ⟨⟨w.r,w.s,wrap e f w.data,w.good.wrap he hf,h.extend hx hy w.fits⟩,
    by change (wrap e f w.data).length ≤ n+2; simp [wrap];omega⟩

theorem immediate (hx : ¬Walls.incident e x) (hy : ¬Walls.incident e y)
    (hg : ends g x y) (hi : inside X g) : can X e x y 1 := by
  have hc : valid X x y [(g,false)] := by simp [valid,hi,hg]
  refine ⟨⟨x,y,[(g,false)],hc,?_⟩,le_rfl⟩
  intro Q σ τ
  simp only [drive,observe]
  constructor
  · rintro ⟨η,h,hq,rfl⟩
    exact ⟨h,by rwa [h.2.2 x hx,h.2.2 y hy]⟩
  rintro ⟨h,hq⟩
  exact ⟨τ,h,by rwa [← h.2.2 x hx,← h.2.2 y hy],rfl⟩

end XY.Square.Helm
