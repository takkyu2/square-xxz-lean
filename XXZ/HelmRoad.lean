module

public import XXZ.HelmMap

/-!
# Moving one strand by two steps or finishing at a corner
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

theorem Map.two (h : Map A X k) (hx : x ∈ A) (hy : y ∈ A)
    (he : inside X e) (h₁ : ¬Walls.incident e x) (h₂ : ¬Walls.incident e y)
    (hf : ends f x b) (hg : ends g b y) (hb : b ∈ A) : can X e x y (3+2*(k+1)) := by
  obtain ⟨t,a,ht,ha⟩ := h.spare b hb x y
  have hb' : b ∈ without X x y :=
    mem_filter.mpr ⟨h.sub hb,hf.distinct,hg.distinct.symm⟩
  obtain ⟨hi,hx',_⟩ := safe ht ha hb'
  have hl : Slide t g a b y := ⟨ht,hg,(mem_filter.mp ha).2.2.symm⟩
  exact h.use hx hy he h₁ h₂ ht ha hb' (corner hl hx' hf hi
    (hg.inside (h.sub hb) (h.sub hy)) (hf.inside (h.sub hx) (h.sub hb)))

theorem Map.march (h : Map A X k) (hx : x ∈ A) (hy : y ∈ A)
    (he : inside X e) (h₁ : ¬Walls.incident e x) (h₂ : ¬Walls.incident e y)
    (hf : ends f x b) (hg : ends g b a) (hb : b ∈ A) (ha : a ∈ A)
    (hn : y ≠ x) (hx' : x ≠ a) (hy' : y ≠ a) (hy'' : y ≠ b)
    (hv : can X f a y n) : can X e x y (n+2+2*(k+1)) := by
  have ha' : a ∈ without X x y := mem_filter.mpr ⟨h.sub ha,hx',hy'⟩
  have hb' : b ∈ without X x y := mem_filter.mpr ⟨h.sub hb,hf.distinct,hy''⟩
  obtain ⟨hi,hx₁,hy₁⟩ := safe hg.symm ha' hb'
  refine h.use hx hy he h₁ h₂ hg.symm ha' hb' (Slide.down ⟨hg.symm,hf.symm,hx'.symm⟩ hi
    (hf.inside (h.sub hx) (h.sub hb)) hx₁ hy₁ ?_)
  simpa [moved,hn] using hv

end XY.Square.Helm
