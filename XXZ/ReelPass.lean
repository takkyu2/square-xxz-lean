module

public import XXZ.ReelSite

/-!
# Transport of a single site check
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {w : List (Record L)} {X : Finset (Site L)}
  {f : ℕ → Option (Record L)} {e : Edge L}
  {σ τ η : Config (Site L)} {Q : Config (Site L) → Prop}
  {α : Fin w.length → ℕ}

variable {a b : Letter L} {x : Site L} {σ' τ' : Config (Site L)}

theorem send (h : site a σ τ x) (hi : σ x=σ' x) (hj : τ x=τ' x)
    (he : ∀ e, Walls.incident e x → (a=some (e,true) ↔ b=some (e,true)))
    (ht : ∀ e, b=some (e,true) → Walls.incident e x → ∀ y, Walls.incident e y →
      σ y=σ' y ∧ τ y=τ' y) : site b σ' τ' x := by
  constructor
  · intro e hb hx
    obtain ⟨h₁,h₂⟩ := h.1 e ((he e hx).mpr hb) hx
    obtain ⟨h₃,h₄⟩ := ht e hb hx _ (.inl rfl)
    obtain ⟨h₅,h₆⟩ := ht e hb hx _ (.inr rfl)
    exact ⟨h₃.symm.trans (h₁.trans h₅),h₄.symm.trans (h₂.trans h₆)⟩
  intro hn
  rw [← hi,← hj]
  exact h.2 fun e ha hx => hn e ((he e hx).mp ha) hx

theorem incident_in (he : Helm.inside X e) (hx : Walls.incident e x) : x ∈ X := by
  rcases hx with rfl|rfl
  · exact he.1
  exact he.2

theorem cut_iff (hx : x ∈ X) (he : Walls.incident e x) :
    cut X a=some (e,true) ↔ a=some (e,true) :=
  ⟨fun h => (cuts.mp h).1,fun h => cuts.mpr ⟨h,x,hx,he⟩⟩

end XY.Square.Reel
