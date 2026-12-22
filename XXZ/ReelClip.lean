module

public import XXZ.ReelPass

/-!
# Restriction and reinsertion of a coloring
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

variable {a : Letter L} {x : Site L} {σ' τ' : Config (Site L)}

theorem restrict (hc : closed X a) (h : Paired (Region.plain a) σ τ) :
    Paired (Region.plain (cut X a)) (clip X σ) (clip X τ) := by
  apply of_site
  intro x
  by_cases hx : x ∈ X
  · refine send (at_site h x) (clipped hx).symm (clipped hx).symm
      (fun _ he => (cut_iff hx he).symm) ?_
    intro e ha _ y hy
    have hu := cuts.mp ha
    have hv := incident_in (hc _ hu.1 hu.2) hy
    exact ⟨(clipped hv).symm,(clipped hv).symm⟩
  refine ⟨fun e ha he => ?_,fun _ => by simp [clip,hx]⟩
  have hu := cuts.mp ha
  exact (hx (incident_in (hc _ hu.1 hu.2) he)).elim

theorem insert (hc : closed X a) (h : Paired (Region.plain (cut X a)) σ τ)
    (hx : x ∈ X) (hv : ∀ y ∈ X, σ y=σ' y ∧ τ y=τ' y) : site a σ' τ' x := by
  refine send (at_site h x) (hv x hx).1 (hv x hx).2 (fun _ he => cut_iff hx he) ?_
  intro e ha he y hy
  exact hv y (incident_in (hc _ ha ⟨x,hx,he⟩) hy)

end XY.Square.Reel
