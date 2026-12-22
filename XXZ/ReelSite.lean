module

public import XXZ.ReelPart

/-!
# Checking a time transition one site at a time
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

variable {a : Letter L} {x : Site L}
def site (a : Letter L) (σ τ : Config (Site L)) (x : Site L) :=
  (∀ e, a=some (e,true) → Walls.incident e x →
    σ e.1=σ (tip e) ∧ τ e.1=τ (tip e)) ∧
  ((∀ e, a=some (e,true) → ¬Walls.incident e x) → σ x=τ x)

theorem at_site (h : Paired (Region.plain a) σ τ) (x : Site L) : site a σ τ x := by
  constructor
  · rintro e rfl _
    exact ⟨h.1,h.2.1⟩
  intro hn
  cases a with
  | none => exact congrFun (show σ=τ from h) x
  | some m =>
    rcases m with ⟨e,_|_⟩
    · exact congrFun (show σ=τ from h) x
    exact h.2.2 x (hn _ rfl)

theorem of_site (h : ∀ x, site a σ τ x) : Paired (Region.plain a) σ τ := by
  cases a with
  | none => exact funext fun x => (h x).2 (by simp)
  | some m =>
    rcases m with ⟨e,_|_⟩
    · exact funext fun x => (h x).2 (by simp)
    have he := (h e.1).1 e rfl (.inl rfl)
    refine ⟨he.1,he.2,fun x hx => (h x).2 ?_⟩
    rintro e' hh
    obtain rfl := (Prod.mk.inj (Option.some.inj hh)).1
    exact hx

end XY.Square.Reel
